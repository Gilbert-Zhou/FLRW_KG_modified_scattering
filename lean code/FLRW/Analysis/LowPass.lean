import FLRW.Analysis.FrequencyBall
import FLRW.Embedding
import FLRW.GradientNorm

/-! Sharp spectral projections, used only for estimates. -/
noncomputable section
open Real Set MeasureTheory
namespace FLRW
variable {d : ℕ} {R S s : ℝ} {f : CField d}

def lowPass (R : ℝ) (f : CField d) : CField d :=
  FT.symm (((Lp.memLp (FT f)).indicator
    (s := Metric.closedBall (0 : Space d) R) measurableSet_closedBall.nullMeasurableSet).toLp _)

theorem lowPass_ae (R : ℝ) (f : CField d) :
    ∀ᵐ ξ ∂volume, FT (lowPass R f) ξ = if ‖ξ‖ ≤ R then FT f ξ else 0 := by
  rw [lowPass,FT.apply_symm_apply]
  filter_upwards [((Lp.memLp (FT f)).indicator (s := Metric.closedBall (0 : Space d) R)
    measurableSet_closedBall.nullMeasurableSet).coeFn_toLp] with ξ hξ
  rw [hξ]
  simp only [Set.indicator,Metric.mem_closedBall,dist_zero_right]

theorem lowPass_inBall (R : ℝ) (f : CField d) : InBall R (lowPass R f) := by
  filter_upwards [lowPass_ae R f] with ξ hξ h
  rw [hξ,ite_eq_right h.not_ge]

theorem lowPass_norm (R : ℝ) (f : CField d) : ‖lowPass R f‖ ≤ ‖f‖ := by
  rw [← FT.norm_map f,← FT.norm_map (lowPass R f)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lowPass_ae R f] with ξ hξ
  rw [hξ]
  split <;> simp

theorem lowPass_diff (h : R ≤ S) (f : CField d) :
    InBall S (lowPass S f - lowPass R f) ∧
    ‖lowPass S f - lowPass R f‖ ≤ ‖f-lowPass R f‖ := by
  constructor
  · unfold InBall
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (FT (lowPass S f)) (FT (lowPass R f)),lowPass_inBall R f,lowPass_inBall S f] with ξ hx h₁ h₂ hξ
    rw [hx,Pi.sub_apply,h₁ (h.trans_lt hξ),h₂ hξ,sub_self]
  · rw [← FT.norm_map (lowPass S f - lowPass R f),← FT.norm_map (f - lowPass R f),
      map_sub,map_sub]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (FT (lowPass S f)) (FT (lowPass R f)),
      Lp.coeFn_sub (FT f) (FT (lowPass R f)),lowPass_ae S f,lowPass_ae R f]
      with ξ h₁ h₂ hx hy
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,hx,hy]
    split
    · exact le_rfl
    · next hh => simp [not_le.mpr (h.trans_lt (lt_of_not_ge hh))]

theorem InH.highPass (hf : InH s 0 f) (hs : 0 ≤ s) (hR : 0 < R) :
    ‖f-lowPass R f‖ ≤ R ^ (-s) * hNorm s 0 f := by
  rw [← norm_coord hf,← FT.norm_map (f - lowPass R f),map_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (FT f) (FT (lowPass R f)),lowPass_ae R f,coord_ae hf] with ξ h1 h2 h3
  rw [h1,Pi.sub_apply,h2,h3,weighted,norm_smul,Real.norm_eq_abs,abs_of_pos (weight_pos _ _ _)]
  split
  · rw [sub_self,norm_zero]
    exact mul_nonneg (rpow_nonneg hR.le _) (mul_nonneg (weight_pos _ _ _).le (norm_nonneg _))
  · next h =>
    rw [sub_zero,← mul_assoc,rpow_neg hR.le,weight_noLog]
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [← div_eq_inv_mul,one_le_div (rpow_pos_of_pos hR _)]
    exact rpow_le_rpow hR.le ((lt_of_not_ge h).le.trans (norm_le_bracket _)) hs

theorem WeakGradient.fourier_energy {G : Fin d → CField d} (hg : WeakGradient f G) :
    Integrable (fun ξ => ‖ξ‖^2 * ‖FT f ξ‖^2) ∧
      (∫ ξ, ‖ξ‖^2 * ‖FT f ξ‖^2) = gradNorm G ^ 2 := by
  have eq (ξ : Space d) : ‖ξ‖^2 * ‖FT f ξ‖^2 = hDensity 1 0 f ξ - ‖FT f ξ‖^2 := by
    rw [hDensity,weight_noLog,rpow_one,bracket_sq]
    ring
  simp_rw [eq]
  exact ⟨hg.inH.integrable_density.sub (lp_sq_integrable _),by
    rw [integral_sub hg.inH.integrable_density (lp_sq_integrable _),
      ← hNorm_sq hg.inH, hg.energy, ← lp_two_sq,FT.norm_map,add_sub_cancel_left]⟩

theorem WeakGradient.highPass {G : Fin d → CField d} (hg : WeakGradient f G)
    (hR : 0 < R) : ‖f-lowPass R f‖ ≤ R⁻¹ * gradNorm G := by
  have hg' : 0 ≤ gradNorm G := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (inv_pos.mpr hR).le hg')
  rw [← FT.norm_map (f-lowPass R f),map_sub,lp_two_sq,mul_pow,← hg.fourier_energy.2,
    ← integral_const_mul]
  refine integral_mono_ae (lp_sq_integrable _) (hg.fourier_energy.1.const_mul _) ?_
  filter_upwards [Lp.coeFn_sub (FT f) (FT (lowPass R f)),lowPass_ae R f] with ξ h1 h2
  rw [h1,Pi.sub_apply,h2,← mul_assoc,← mul_pow]
  split
  · rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  · next h =>
    rw [sub_zero]
    apply le_mul_of_one_le_left (sq_nonneg _)
    have hb : 1 ≤ R⁻¹ * ‖ξ‖ := by rw [← div_eq_inv_mul,one_le_div hR]; exact (lt_of_not_ge h).le
    exact one_le_pow₀ hb

end FLRW
