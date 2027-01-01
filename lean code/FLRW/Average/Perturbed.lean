import FLRW.Evolution.Gronwall

/-! An additive error in a two-sided differential comparison. The scalar
auxiliary energy is regular at zeros, also when the error vanishes. -/
noncomputable section
open Set Real Filter Topology
namespace FLRW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a g : ℝ → E} {x y K D : ℝ}

theorem two_sided_growth {I : Set ℝ} (hc : OrdConnected I)
    (ha : ContinuousOn a I) (hd : ∀ t ∈ interior I, HasDerivAt a (g t) t)
    (hg : ∀ t ∈ interior I, ‖g t‖ ≤ K * ‖a t‖) (hx : x ∈ I) (hy : y ∈ I) :
    ‖a y‖ ≤ exp (K*|y-x|) * ‖a x‖ := by
  have hs := hc.uIcc_subset hx hy
  have ht := ha.mono hs
  have hi := interior_mono hs
  rcases le_total x y with hxy | hyx
  · rw [uIcc_of_le hxy,interior_Icc] at hi
    rw [uIcc_of_le hxy] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact forward_norm_le hxy ht (g := g) (fun _ h => hd _ (hi h)) (fun _ h => hg _ (hi h))
  · rw [uIcc_of_ge hyx,interior_Icc] at hi
    rw [uIcc_of_ge hyx] at ht
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact backward_norm_le hyx ht (g := g) (fun _ h => hd _ (hi h)) (fun _ h => hg _ (hi h))

theorem perturbed_growth {I : Set ℝ} (hc : OrdConnected I) (hk : 0 ≤ K) (hD : 0 ≤ D)
    (ha : ContinuousOn a I) (hd : ∀ t ∈ interior I, HasDerivAt a (g t) t)
    (hg : ∀ t ∈ interior I, ‖g t‖ ≤ K * ‖a t‖ + D)
    (hx : x ∈ I) (hy : y ∈ I) (hxy : |y-x| ≤ 1) :
    ‖a y‖ ≤ exp (K+1) * (‖a x‖+D) := by
  let F := fun t => ‖a t‖^2+D^2
  let G := fun t => 2 * inner ℝ (a t) (g t)
  have hf : ContinuousOn F I := (ha.norm.pow 2).add continuousOn_const
  have h1 : ∀ t ∈ interior I, HasDerivAt F (G t) t :=
    fun t ht => (hd _ ht).norm_sq.add_const _
  have hnorm (t : ℝ) : ‖F t‖ = ‖a t‖^2+D^2 :=
    Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h2 : ∀ t ∈ interior I, ‖G t‖ ≤ (2*K+1) * ‖F t‖ := by
    intro t ht
    unfold G
    rw [hnorm,Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    have h := (abs_real_inner_le_norm (a t) (g t)).trans
      (mul_le_mul_of_nonneg_left (hg t ht) (norm_nonneg _))
    nlinarith [sq_nonneg (‖a t‖-D),mul_nonneg hk (sq_nonneg D)]
  have h := two_sided_growth hc hf h1 h2 hx hy
  rw [hnorm,hnorm] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,← exp_nat_mul,Nat.cast_ofNat]
  refine (le_add_of_nonneg_right (sq_nonneg D)).trans (h.trans ?_)
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (by nlinarith [norm_nonneg (a x)])
    (by positivity) (exp_pos _).le

end FLRW
