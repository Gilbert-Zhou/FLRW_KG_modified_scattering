import FLRW.Spaces
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.Clopen

/-! Comparison by integration of a.e. derivatives. Only the positive-time
derivative is required, since the lower endpoint is omitted in Ioc. -/
noncomputable section
open Set MeasureTheory Filter Topology Real
namespace FLRW
variable {f g : ℝ → ℝ} {x y K : ℝ}

def ACForward (f : ℝ → ℝ) : Prop := ∀ R ≥ (0:ℝ), AbsolutelyContinuousOnInterval f 0 R

theorem ACForward.between (h : ACForward f) (hx : 0 ≤ x) (hxy : x ≤ y) :
    AbsolutelyContinuousOnInterval f x y := by
  apply (h y (hx.trans hxy)).mono
  rw [uIcc_of_le hxy,uIcc_of_le (hx.trans hxy)]
  exact Icc_subset_Icc hx le_rfl

theorem ACForward.sub (h : ACForward f) (hg : ACForward g) : ACForward (fun t => f t-g t) :=
  fun R hR => (h R hR).sub (hg R hR)

theorem ACForward.add (h : ACForward f) (hg : ACForward g) : ACForward (fun t => f t+g t) :=
  fun R hR => (h R hR).add (hg R hR)

theorem ACForward.mul (h : ACForward f) (hg : ACForward g) : ACForward (fun t => f t*g t) :=
  fun R hR => (h R hR).mul (hg R hR)

theorem ac_of_smooth (h : ContDiffOn ℝ 1 f forwardTime) : ACForward f := by
  intro R hr
  apply ContDiffOn.absolutelyContinuousOnInterval
  exact h.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)

theorem ac_le (hxy : x ≤ y) (hf : AbsolutelyContinuousOnInterval f x y)
    (h : ∀ᵐ t : ℝ, t ∈ Ioc x y → ∃ D : ℝ, HasDerivAt f D t ∧ 0 ≤ D) :
    f x ≤ f y := by
  rw [← sub_nonneg,← hf.integral_deriv_eq_sub, intervalIntegral.integral_of_le hxy]
  apply setIntegral_nonneg_of_ae_restrict
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioc] with t h₁ h₂
  obtain ⟨D,hd,hD⟩ := h₁ h₂
  exact hD.trans_eq hd.deriv.symm

theorem ac_exp (K : ℝ) : ACForward (fun t => exp (K*t)) :=
  ac_of_smooth (show ContDiff ℝ 1 (fun t : ℝ => exp (K*t)) by fun_prop).contDiffOn

theorem ac_two_sided (hf : ACForward f) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioc x y → HasDerivAt f (g t) t ∧ |g t| ≤ K * f t) :
    exp (K*x) * f x ≤ exp (K*y) * f y ∧ exp (-K*y) * f y ≤ exp (-K*x) * f x := by
  constructor
  · refine ac_le hxy (((ac_exp K).mul hf).between hx hxy) ?_
    filter_upwards [hd] with t h ht
    have hh := ((hasDerivAt_id' t).const_mul K).exp
    rw [mul_one] at hh
    refine ⟨_,hh.mul (h ht).1,?_⟩
    rw [mul_assoc,← mul_add]
    exact mul_nonneg (exp_pos _).le (by linarith [(abs_le.mp (h ht).2).1])
  · rw [← neg_le_neg_iff]
    refine ac_le (f := fun t => -(exp (-K*t) * f t)) hxy (((ac_exp (-K)).mul hf).between hx hxy).neg ?_
    filter_upwards [hd] with t h ht
    have hh := ((hasDerivAt_id' t).const_mul (-K)).exp
    rw [mul_one] at hh
    refine ⟨_,(hh.mul (h ht).1).neg,?_⟩
    rw [mul_assoc,← mul_add,neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [(abs_le.mp (h ht).2).2])

end FLRW
