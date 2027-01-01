import FLRW.Band.Slope

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : ℝ → E} {B b : ℝ → ℝ} {x y : ℝ}

/-- Compare increments using the projection on the actual increment vector.
The derivatives are only needed on the open interval, even for x = 0. -/
theorem variation_le (hxy : x ≤ y) (hc : ContinuousOn f (Icc x y))
    (hB : ContinuousOn B (Icc x y)) (hf : ∀ t ∈ Ioo x y, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Ioo x y, HasDerivAt B (b t) t)
    (hg : ∀ t ∈ Ioo x y, ‖g t‖ ≤ b t) : ‖f y - f x‖ ≤ B y - B x := by
  let v := f y - f x
  have h (u : E) : inner ℝ u v ≤ ‖u‖ * (B y - B x) := by
    let F := fun t => ‖u‖ * B t - inner ℝ u (f t)
    have h1 (t : ℝ) (ht : t ∈ interior (Icc x y)) :
        HasDerivAt F (‖u‖ * b t - inner ℝ u (g t)) t := by
      rw [interior_Icc] at ht
      have hi := (hasDerivAt_const t u).inner ℝ (hf t ht)
      rw [inner_zero_left,add_zero] at hi
      exact ((hb t ht).const_mul _).sub hi
    have hm : MonotoneOn F (Icc x y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        ((continuousOn_const.mul hB).sub (continuousOn_const.inner hc))
        (fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt)
      intro t ht
      change 0 ≤ deriv F t
      rw [(h1 t ht).deriv]
      rw [interior_Icc] at ht
      exact sub_nonneg.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hg t ht) (norm_nonneg _))))
    have h2 := hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
    unfold F at h2
    unfold v
    rw [inner_sub_right,mul_sub]
    linarith
  have h0 : 0 ≤ B y - B x := by
    have hm : MonotoneOn B (Icc x y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hB
      · rw [interior_Icc]
        exact fun t ht => (hb t ht).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro t ht
      rw [(hb t ht).deriv]
      exact (norm_nonneg _).trans (hg t ht)
    exact sub_nonneg.mpr (hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy)
  rcases (norm_nonneg v).eq_or_lt with hzero | hpos
  · exact hzero.ge.trans h0
  have hv := h v
  rw [real_inner_self_eq_norm_sq,sq] at hv
  exact le_of_mul_le_mul_left hv hpos

end FLRW
