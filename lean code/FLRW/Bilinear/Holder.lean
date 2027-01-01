import FLRW.Bilinear.Base

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

lemma weighted_mass {F H : Space d → ℝ} (hm : Measurable F) (hn : Measurable H)
    (hf : ∀ x, 0 ≤ F x) (hh : ∀ x, 0 ≤ H x)
    (hF : Mass F I) (hH : Mass H L) (ha : a ∈ Icc (0:ℝ) 1) :
    Mass (fun x => F x ^ (1-a) * H x ^ a) (I^(1-a) * L^a) := by
  have hp := sub_nonneg.mpr ha.2
  have ht := ha.1
  have hI := integral_nonneg (μ:=volume) hf
  have hL := integral_nonneg (μ:=volume) hh
  have hi := hI.trans hF.2
  have hl := hL.trans hH.2
  have hq := ENNReal.lintegral_mul_norm_pow_le (μ:=volume) hm.ennreal_ofReal.aemeasurable
    hn.ennreal_ofReal.aemeasurable hp ht (sub_add_cancel _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hF.1 (.of_forall hf),
    ← ofReal_integral_eq_lintegral_ofReal hH.1 (.of_forall hh),
    ENNReal.ofReal_rpow_of_nonneg hI hp,ENNReal.ofReal_rpow_of_nonneg hL ht,
    ← ENNReal.ofReal_mul (rpow_nonneg hI _)] at hq
  refine Mass.of_extended ((hm.pow_const _).mul (hn.pow_const _))
    (fun _ => mul_nonneg (rpow_nonneg (hf _) _) (rpow_nonneg (hh _) _)) (by positivity) ?_
  refine le_trans (le_of_eq ?_) (hq.trans (ENNReal.ofReal_le_ofReal ?_))
  · apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (rpow_nonneg (hf _) _),ENNReal.ofReal_rpow_of_nonneg (hf _) hp,
      ENNReal.ofReal_rpow_of_nonneg (hh _) ht]
  exact mul_le_mul (rpow_le_rpow hI hF.2 hp) (rpow_le_rpow hL hH.2 ht)
    (by positivity) (by positivity)

lemma mass_of_le {F H : Space d → ℝ} (hm : Measurable F) (hf : ∀ x, 0 ≤ F x)
    (hH : Mass H I) (h : ∀ᵐ x ∂volume, F x ≤ H x) : Mass F I := by
  have hi : Integrable F := by
    refine hH.1.mono' hm.aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rwa [Real.norm_of_nonneg (hf x)]
  exact ⟨hi,(integral_mono_ae hi hH.1 h).trans hH.2⟩

end FLRW.Bilinear
