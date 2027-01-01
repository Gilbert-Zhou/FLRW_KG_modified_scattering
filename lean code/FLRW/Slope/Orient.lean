import FLRW.Slope.Direction

/-! Pay for an increment at the endpoint with larger derivative. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {d : ℕ} {g : Space d → ℂ} {q β : ℝ}

def chosen (i : Fin d) (g : Space d → ℂ) (q β : ℝ) (x : Space d) (z : ℝ) :=
  if ‖g (x+z • axis i)‖ ≤ ‖g x‖ then variation i g q β x z else 0

lemma chosen_meas (i : Fin d) (hg : Measurable g) (q β : ℝ) :
    Measurable (Function.uncurry (chosen i g q β)) := by
  unfold Function.uncurry chosen
  refine Measurable.ite (measurableSet_le ?_ ?_) (variation_meas i hg q β) measurable_const <;>
    fun_prop

lemma endpoints (i : Fin d) (g : Space d → ℂ) (q β : ℝ) (x : Space d) (z : ℝ) :
    ENNReal.ofReal (variation i g q β x z) ≤ ENNReal.ofReal (chosen i g q β x z) +
      ENNReal.ofReal (chosen i g q β (x+z • axis i) (-z)) := by
  by_cases h : ‖g (x+z • axis i)‖ ≤ ‖g x‖
  · rw [chosen, ite_eq_left h]
    exact le_add_of_nonneg_right bot_le
  apply le_add_of_nonneg_of_le bot_le
  rw [chosen,neg_smul,add_neg_cancel_right,ite_eq_left (le_of_not_ge h),variation,variation,
    neg_smul,add_neg_cancel_right,abs_neg,norm_sub_rev]

lemma swap_bound (i : Fin d) (U V : Space d → ℝ → ℝ≥0∞)
    (hu : Measurable (Function.uncurry U)) (hv : Measurable (Function.uncurry V))
    (h : ∀ x z, V x z ≤ U x z + U (x+z • axis i) (-z)) :
    (∫⁻ x, ∫⁻ z, V x z) ≤ 2 * ∫⁻ x, ∫⁻ z, U x z := by
  let A z := ∫⁻ x, U x z
  have ha : Measurable A := Measurable.lintegral_prod_left (f := U) hu
  change (∫⁻ x, ∫⁻ z, V x z) ≤ 2 * ∫⁻ x, ∫⁻ z, U x z
  rw [lintegral_lintegral_swap (f := V) hv.aemeasurable,
    lintegral_lintegral_swap (f := U) hu.aemeasurable, two_mul]
  change _ ≤ (∫⁻ z, A z) + ∫⁻ z, A z
  have he : (∫⁻ z, A z) + ∫⁻ z, A z = ∫⁻ z, A z + A (-z) := by
    rw [lintegral_add_left ha, (Measure.measurePreserving_neg volume).lintegral_comp ha]
  rw [he]
  apply lintegral_mono
  intro z
  have hm (t : ℝ) : Measurable (fun x => U x t) :=
    hu.comp (measurable_id.prodMk measurable_const)
  refine (lintegral_mono (fun x => h x z)).trans_eq ?_
  change (∫⁻ x, U x z + U (x+z • axis i) (-z)) = _
  rw [lintegral_add_left (hm z),
    (measurePreserving_add_right volume (z • axis i)).lintegral_comp (hm (-z))]

lemma orient (i : Fin d) (hg : Measurable g) (q β : ℝ) :
    totalVar i g q β ≤
      2 * ∫⁻ x, ∫⁻ z, ENNReal.ofReal (chosen i g q β x z) := by
  exact swap_bound i (fun x z => ENNReal.ofReal (chosen i g q β x z))
    (fun x z => ENNReal.ofReal (variation i g q β x z))
    (chosen_meas i hg q β).ennreal_ofReal (variation_meas i hg q β).ennreal_ofReal
    (endpoints i g q β)

end FLRW.Slope
