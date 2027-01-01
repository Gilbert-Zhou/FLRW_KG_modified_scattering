import FLRW.Flow.GrowthComparison

noncomputable section
open Set Real Filter Topology
namespace FLRW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a g : ℝ → E} {x y K : ℝ}

lemma backward_norm_le (hxy : x ≤ y) (ha : ContinuousOn a (Icc x y))
    (hd : ∀ t ∈ Ioo x y, HasDerivAt a (g t) t)
    (hg : ∀ t ∈ Ioo x y, ‖g t‖ ≤ K * ‖a t‖) :
    ‖a x‖ ≤ exp (K*(y-x)) * ‖a y‖ := by
  have hm := weighted_norm_monotone (convex_Icc x y) ha (g := g) (K := K)
    (by rw [interior_Icc]; exact hd) (by rw [interior_Icc]; exact hg)
  have h := hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  change exp (2*K*x) * ‖a x‖ ^ 2 ≤ exp (2*K*y) * ‖a y‖ ^ 2 at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← exp_nat_mul,Nat.cast_ofNat]
  apply (mul_le_mul_iff_right₀ (exp_pos (2*K*x))).mp
  rwa [← mul_assoc,← Real.exp_add,show 2*K*x+2*(K*(y-x)) = 2*K*y by ring]

lemma forward_norm_le (hxy : x ≤ y) (ha : ContinuousOn a (Icc x y))
    (hd : ∀ t ∈ Ioo x y, HasDerivAt a (g t) t)
    (hg : ∀ t ∈ Ioo x y, ‖g t‖ ≤ K * ‖a t‖) :
    ‖a y‖ ≤ exp (K*(y-x)) * ‖a x‖ := by
  have hsub : MapsTo (fun t : ℝ => -t) (Icc (-y) (-x)) (Icc x y) :=
    fun t ht => ⟨le_neg.mp ht.2,neg_le.mp ht.1⟩
  have ho : MapsTo (fun t : ℝ => -t) (Ioo (-y) (-x)) (Ioo x y) :=
    fun t ht => ⟨lt_neg.mp ht.2,neg_lt.mp ht.1⟩
  have ht : ∀ t ∈ Ioo (-y) (-x), HasDerivAt (fun z => a (-z)) (-(g (-t))) t := by
    intro t ht
    simpa only [neg_smul,one_smul,Function.comp_def] using
      (hd _ (ho ht)).scomp t (hasDerivAt_id' t).neg
  have hh : ∀ t ∈ Ioo (-y) (-x), ‖-(g (-t))‖ ≤ K * ‖a (-t)‖ := by
    intro t ht
    rw [norm_neg]
    exact hg _ (ho ht)
  have h := backward_norm_le (neg_le_neg hxy)
    (ha.comp continuous_neg.continuousOn hsub) (g := fun t => -(g (-t))) ht hh
  simpa only [Function.comp_apply,neg_neg,neg_sub_neg] using h

end FLRW
