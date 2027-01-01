import FLRW.Linear.Estimates
import FLRW.Linear.StrongContinuity
import FLRW.Interpolation

/-! The prescribed terminal amplitude in the L² topology of the paper. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d)

@[simp] theorem carrier_norm (t : ℝ) : ‖M.carrierWave t‖ = 1 := by
  rw [carrierWave,Complex.norm_exp]
  simp

theorem carrier_ne_zero (t : ℝ) : M.carrierWave t ≠ 0 := Complex.exp_ne_zero _

theorem Z_free (t : ℝ) (w : CField d) : M.Z t (M.C₀ t w,M.D₀ t w) = w := by
  let v := M.carrierWave t • w
  have hd : M.D₀ t w = M.m • (unpack v).2 := by
    simp [D₀,unpack,v]
  have he : complexify (M.C₀ t w) - (Complex.I / M.m) • complexify (M.D₀ t w) =
      pack (unpack v) := by
    rw [hd,map_smul,← real_smul_field,smul_smul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr M.mass.ne')]
    rfl
  rw [Z,he,pack_unpack]
  exact inv_smul_smul₀ (M.carrier_ne_zero t) w

theorem Z_sub (t : ℝ) (u v : Data d) : M.Z t (u-v) = M.Z t u - M.Z t v := by
  simp only [Z,Prod.fst_sub,Prod.snd_sub,map_sub,smul_sub]
  abel

theorem Z_norm (t : ℝ) (u : Data d) :
    ‖M.Z t u‖ ≤ ‖u.1‖ + M.m⁻¹ * ‖u.2‖ := by
  rw [Z,norm_smul,norm_inv,M.carrier_norm,inv_one,one_mul]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_smul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos M.mass,
    one_div,norm_complexify,norm_complexify]

theorem Z_error (t : ℝ) (u : Data d) (w : CField d) :
    ‖M.Z t u - w‖ ≤ ‖u.1-M.C₀ t w‖ + M.m⁻¹ * ‖u.2-M.D₀ t w‖ := by
  have h := M.Z_norm t (u-(M.C₀ t w,M.D₀ t w))
  rw [M.Z_sub,M.Z_free] at h
  exact h

theorem Spectral.Z_estimate {M : Model d} {t : ℝ} {w : CField d} {u : Data d}
    (h : M.Spectral t w u) (ht : 0 ≤ t) (hw : InH (1/2) 0 w) :
    ‖M.Z t u - w‖ ≤ (√2 * M.posConstant + M.m⁻¹ * (√2 * M.velConstant)) *
      T t ^ (-(M.ν * (1/2))) * hNorm (1/2) 0 w := by
  have hw' : InH (0+1/2) 0 w := by rwa [zero_add]
  have hp := (h.position_estimate ht (by norm_num) (by norm_num) hw').2
  have hv := (h.velocity_estimate ht le_rfl (by norm_num) hw').2
  simp only [zero_add,hNorm_basic,norm_complexify] at hp hv
  exact (M.Z_error t u w).trans ((add_le_add hp
    (mul_le_mul_of_nonneg_left hv (inv_pos.mpr M.mass).le)).trans_eq (by rw [neg_mul]; ring))

theorem spectral_limit {w : CField d} {U : Path d}
    (hw : InH (1/2) 0 w) (h : ∀ t ≥ (0:ℝ), M.Spectral t w (U t)) :
    Tendsto (fun t => M.Z t (U t)) atTop (𝓝 w) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (tendsto_rpow_neg_atTop (mul_pos M.ν_pos (by norm_num : (0:ℝ)<1/2))).comp tendsto_T
  have he := (ht.const_mul (√2*M.posConstant + M.m⁻¹ * (√2*M.velConstant))).mul_const
    (hNorm (1/2) 0 w)
  rw [mul_zero,zero_mul] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
  exact (h t ht').Z_estimate ht' hw

theorem wave_limit {w : CField d} (hw : InH (1/2) 0 w) :
    Tendsto (fun t => M.Z t (M.wave hw t)) atTop (𝓝 w) :=
  M.spectral_limit hw fun _ ht => M.wave_spec hw ht

end FLRW.Model
