import FLRW.Weak.Primitive
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The time derivative of a pairing with a moving test. Only the corresponding
fixed-test derivative is needed from the second, merely continuous, argument. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace FLRW
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {t a b : ℝ} {u v w X : ℝ → E}

theorem hasDerivAt_pairing (B : E →L[ℝ] E →L[ℝ] ℝ)
    {r : ℝ} (hu : HasDerivAt u (v t) t) (hw : ContinuousAt w t)
    (h : HasDerivAt (fun y => B (u t) (w y)) r t) :
    HasDerivAt (fun y => B (u y) (w y)) (B (v t) (w t) + r) t := by
  rw [hasDerivAt_iff_tendsto_slope] at hu h ⊢
  have hh := (B.continuous₂.tendsto (v t,w t)).comp
    (hu.prodMk_nhds (hw.tendsto.mono_left nhdsWithin_le_nhds))
  refine (hh.add h).congr' ?_
  filter_upwards with y
  simp only [Function.comp_apply,Function.uncurry_apply_pair,slope_def_module,
    map_smul,map_sub,smul_apply,sub_apply,smul_eq_mul]
  ring

variable [CompleteSpace E]

theorem fixed_pairing_deriv (B : E →L[ℝ] E →L[ℝ] ℝ) {p q : E}
    (hX : ContinuousOn X (Icc a b))
    (h : ∀ y ∈ Icc a b, B p (w y - w t) = B q (∫ s in t..y, X s))
    (ht : t ∈ Ioo a b) : HasDerivAt (fun y => B p (w y)) (B q (X t)) t := by
  have hi : IntervalIntegrable X volume t t := IntervalIntegrable.refl
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    ((hX.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht)
    (hX.continuousAt (Icc_mem_nhds ht.1 ht.2))
  refine (((B q).hasFDerivAt.comp_hasDerivAt t hd).add_const (B p (w t))).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with y hy
  change B p (w y) = B q (∫ s in t..y, X s) + B p (w t)
  rw [← h y hy,map_sub,sub_add_cancel]

theorem moving_pairing_integral (B : E →L[ℝ] E →L[ℝ] ℝ) {D : ℝ → E}
    (hab : a ≤ b) (hu : ∀ t, HasDerivAt u (v t) t) (hv : Continuous v) (hD : Continuous D)
    (hw : ContinuousOn w (Icc a b)) (hX : ContinuousOn X (Icc a b))
    (h : ∀ t ∈ Icc a b, ∀ y ∈ Icc a b,
      B (u t) (w y - w t) = B (D t) (∫ s in t..y, X s)) :
    (∫ t in a..b, B (v t) (w t) + B (D t) (X t)) = B (u b) (w b) - B (u a) (w a) := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hi : ContinuousOn (fun t => B (v t) (w t) + B (D t) (X t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (((B.continuous.comp hv).continuousOn).clm_apply hw).add
      (((B.continuous.comp hD).continuousOn).clm_apply hX)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((B.continuous.comp hc).continuousOn.clm_apply hw) ?_ hi.intervalIntegrable
  intro t ht
  exact hasDerivAt_pairing B (hu t) (hw.continuousAt (Icc_mem_nhds ht.1 ht.2))
    (fixed_pairing_deriv B hX (h t (Ioo_subset_Icc_self ht)) ht)

end FLRW
