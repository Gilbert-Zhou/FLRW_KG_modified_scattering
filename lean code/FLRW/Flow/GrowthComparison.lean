import FLRW.Flow.Paths
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Backward comparison in the Hilbert norm. No differentiability of the
norm at the origin is needed. -/
noncomputable section
open Filter Set Topology Real
namespace FLRW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a g : ℝ → E} {K γ C : ℝ} {I : Set ℝ}

theorem weighted_norm_monotone (hI : Convex ℝ I) (ha : ContinuousOn a I)
    (hd : ∀ x ∈ interior I, HasDerivAt a (g x) x) (hg : ∀ x ∈ interior I, ‖g x‖ ≤ K * ‖a x‖) :
    MonotoneOn (fun x => exp (2*K*x) * ‖a x‖^2) I := by
  have h (x : ℝ) (hx : x ∈ interior I) : HasDerivAt (fun y => exp (2*K*y) * ‖a y‖^2)
      (exp (2*K*x) * (2*K) * ‖a x‖^2 + exp (2*K*x) * (2 * inner ℝ (a x) (g x))) x := by
    have he := ((hasDerivAt_id' x).const_mul (2*K)).exp
    rw [mul_one] at he
    exact he.mul (hd _ hx).norm_sq
  apply monotoneOn_of_deriv_nonneg hI
    ((show Continuous (fun x : ℝ => exp (2*K*x)) by fun_prop).continuousOn.mul (ha.norm.pow 2))
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
  intro x hx
  change 0 ≤ deriv (fun y => exp (2*K*y) * ‖a y‖^2) x
  rw [(h x hx).deriv,mul_assoc (exp _) (2*K),← mul_add]
  apply mul_nonneg (exp_pos _).le
  have hl := (abs_le.mp (abs_real_inner_le_norm (a x) (g x))).1
  nlinarith [mul_le_mul_of_nonneg_left (hg x hx) (norm_nonneg (a x))]

theorem exponential_uniqueness (ha : ContinuousOn a forwardTime)
    (hd : ∀ x > (0:ℝ), HasDerivAt a (g x) x) (hg : ∀ x > (0:ℝ), ‖g x‖ ≤ K * ‖a x‖)
    (hk : K < γ) (he : ∀ᶠ x in atTop, ‖a x‖ ≤ C * exp (-γ*x)) :
    ∀ x ≥ (0:ℝ), a x = 0 := by
  have hm := weighted_norm_monotone (convex_Ici _) ha (g := g) (K := K)
    (by rw [interior_Ici]; exact hd) (by rw [interior_Ici]; exact hg)
  have h0 : Tendsto (fun x : ℝ => C * exp ((K-γ)*x)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr hk)).mpr tendsto_id)
    simpa only [Function.comp_apply,id,mul_zero] using h.const_mul C
  have hb : Tendsto (fun x => exp (K*x) * ‖a x‖) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => mul_nonneg (exp_pos _).le (norm_nonneg _)) ?_ h0
    filter_upwards [he] with x hx
    refine (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← exp_add,sub_mul,neg_mul,sub_eq_add_neg]
  have hz : Tendsto (fun x => exp (2*K*x) * ‖a x‖^2) atTop (𝓝 0) := by
    have hh := hb.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at hh
    refine hh.congr' (.of_forall fun x => ?_)
    rw [mul_pow,← exp_nat_mul,Nat.cast_ofNat,← mul_assoc]
  intro x hx
  have hle : exp (2*K*x) * ‖a x‖^2 ≤ 0 := by
    apply ge_of_tendsto hz
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hm hx (hx.trans hy) hy
  by_contra hn
  exact (mul_pos (exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge hle

end FLRW
