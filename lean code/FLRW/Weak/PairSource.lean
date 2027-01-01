import FLRW.Weak.MovingPair

/-! A paired integration by parts formula with an L¹ source. -/
noncomputable section
open Set MeasureTheory
namespace FLRW
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ} {u v w X Z : ℝ → E}

theorem primitive_interval (hab : a ≤ b) (hZ : IntervalIntegrable Z volume a b) :
    PrimitiveOn (Icc a b) (fun y => ∫ s in a..y, Z s) Z := by
  have hu := uIcc_of_le hab
  have hi : ∀ ⦃x y⦄, x ∈ Icc a b → y ∈ Icc a b → IntervalIntegrable Z volume x y := by
    intro x y hx hy
    exact hZ.mono_set (by rw [hu]; exact ordConnected_Icc.uIcc_subset hx hy)
  refine ⟨?_,hi,?_⟩
  · rw [← hu]
    exact intervalIntegral.continuousOn_primitive_interval' hZ left_mem_uIcc
  · intro x y hx hy
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hi (left_mem_Icc.mpr hab) hx) (hi hx hy))

theorem primitive_test (hu : ∀ t, HasDerivAt u (v t) t) (hv : Continuous v) :
    PrimitiveOn (Icc a b) u v :=
  ⟨(continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt).continuousOn,
    fun x y _ _ => hv.intervalIntegrable x y,
    fun x y _ _ => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hu t)
      (hv.intervalIntegrable x y)⟩

theorem moving_pairing_source (B : E →L[ℝ] E →L[ℝ] ℝ) {D : ℝ → E}
    (hab : a ≤ b) (hu : ∀ t, HasDerivAt u (v t) t) (hv : Continuous v) (hD : Continuous D)
    (hw : ContinuousOn w (Icc a b)) (hX : ContinuousOn X (Icc a b))
    (hZ : IntervalIntegrable Z volume a b)
    (h : ∀ t ∈ Icc a b, ∀ y ∈ Icc a b,
      B (u t) (w y - w t - (∫ s in t..y, Z s)) = B (D t) (∫ s in t..y, X s)) :
    (∫ t in a..b, B (v t) (w t) + B (D t) (X t) + B (u t) (Z t)) =
      B (u b) (w b) - B (u a) (w a) := by
  let P := fun y => ∫ s in a..y, Z s
  have hp : PrimitiveOn (Icc a b) P Z := primitive_interval hab hZ
  have h1 := moving_pairing_integral B hab hu hv hD (hw.sub hp.cont) hX (by
    intro t ht y hy
    have he := h t ht y hy
    rw [hp.eqn ht hy] at he
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact he)
  have h2 := PrimitiveOn.bilin ordConnected_Icc B (primitive_test hu hv) hp
  have hi : IntervalIntegrable (fun t => B (v t) ((w-P) t) + B (D t) (X t)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact ((B.continuous.comp hv).continuousOn.clm_apply (hw.sub hp.cont)).add
      ((B.continuous.comp hD).continuousOn.clm_apply hX)
  have h3 := h2.eqn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  refine Eq.trans ?_ ((intervalIntegral.integral_add hi
    (h2.integ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab))).trans ?_)
  · apply intervalIntegral.integral_congr
    intro t _
    simp only [Pi.sub_apply,map_sub]
    abel
  · rw [h1,h3,Pi.sub_apply,Pi.sub_apply,map_sub,map_sub]
    abel

end FLRW
