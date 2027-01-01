import FLRW.Weak.LinearAt

/-! Uniform-in-time bounds in the original amplitude norm. -/
noncomputable section
open MeasureTheory Real
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r t : ℝ} {x : CField d} {D : Data d} {F : RField d}

theorem Spectral.position (he : M.Spectral t x D) (ht : 0 ≤ t) (hx : InH s r x) :
    HBound s r (complexify D.1) (√M.energyBound * hNorm s r x) := by
  apply hBound_of_pairDensity hx (sqrt_nonneg _)
  filter_upwards [he.density_le ht s r,quad_amp_complexify D.1] with ξ hξ hq
  rw [sq_sqrt M.energyBound_pos.le]
  refine le_trans ?_ hξ
  change weight s r ξ ^ 2 * quad (ampPair (complexify D.1) ξ) ≤ _
  rw [hq,M.actionDensity_eq]
  exact mul_le_mul_of_nonneg_left (M.cost_fst ht ξ (freqPair D ξ)) (sq_nonneg _)

theorem Spectral.force (he : M.Spectral t x (0,F)) (ht : 0 ≤ t)
    (hf : InH s r (complexify F)) :
    HBound s r x (√M.energyBound / M.m * hNorm s r (complexify F)) := by
  apply hBound_of_pairDensity hf (div_nonneg (sqrt_nonneg _) M.mass.le)
  filter_upwards [he.pair_le ht s r,quad_amp_complexify F] with ξ hξ hq
  refine hξ.trans ?_
  change _ ≤ _ * (weight s r ξ ^ 2 * quad (ampPair (complexify F) ξ))
  rw [hq,div_pow,sq_sqrt M.energyBound_pos.le,M.actionDensity_eq,div_mul_eq_mul_div,
    mul_div_assoc,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ M.energyBound_pos.le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp [cost,freqPair]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos M.mass _)
    (by rw [sq]; exact mul_le_mul_of_nonneg_left (M.mass_le_omega ht ξ) M.mass.le)

theorem Spectral.position_L2 (he : M.Spectral t x D) (ht : 0 ≤ t) :
    ‖D.1‖ ≤ √M.energyBound * ‖x‖ := by
  simpa only [hNorm_basic,norm_complexify] using (he.position ht (inH_basic _)).2

theorem Spectral.force_L2 (he : M.Spectral t x (0,F)) (ht : 0 ≤ t) :
    ‖x‖ ≤ √M.energyBound / M.m * ‖F‖ := by
  simpa only [hNorm_basic,norm_complexify] using (he.force ht (inH_basic _)).2

end FLRW.Model
