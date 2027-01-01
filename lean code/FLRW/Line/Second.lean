import FLRW.Line.Remainder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A second order Taylor estimate and cancellation of the linear term. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d : ℕ} {i : Fin d} {ρ z M : ℝ} {g f b : Space d → ℂ} {x : Space d}

theorem LineDeriv.second_remainder (h : LineDeriv i f g) (hg : Continuous g)
    (h' : LineDeriv i g b) (hb : Continuous b) (hp : 0 ≤ ρ)
    (hi : Integrable (squareStep ρ i b x)) (hz : 0 < z) :
    ‖f (x+z • axis i) - f x - (z • g x + (z^2/2) • b x)‖ ≤
      z^(2+ρ)*√(squareTotal ρ i b x) := by
  have he (t : ℝ) (ht : t ∈ uIoc 0 z) :
      ‖g (x+t • axis i) - g x - t • b x‖ ≤ z^(1+ρ)*√(squareTotal ρ i b x) := by
    rw [uIoc_of_le hz.le] at ht
    rw [← h'.remainder hb]
    exact (line_remainder hb hp ht.1 hi).trans
      (mul_le_mul_of_nonneg_right (rpow_le_rpow ht.1.le ht.2 (by positivity)) (sqrt_nonneg _))
  have hq := intervalIntegral.norm_integral_le_of_norm_le_const he
  have hc : Continuous (fun t : ℝ => g (x+t • axis i)-g x) := by fun_prop
  have hl : Continuous (fun t : ℝ => t • b x) := by fun_prop
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
    h.remainder hg,intervalIntegral.integral_smul_const,integral_id,zero_pow (by decide),
    sub_zero,sub_sub,sub_zero,abs_of_pos hz] at hq
  refine hq.trans_eq ?_
  rw [mul_right_comm,show 2+ρ = (1+ρ)+1 by ring,rpow_add hz (1+ρ),rpow_one]

def linePolynomial (u v : ℂ) (t : ℝ) := t • u + (t^2/2) • v

theorem linePolynomial_identity (u v : ℂ) (t : ℝ) :
    linePolynomial u v t - (2:ℝ) • linePolynomial u v (t/2) = (t^2/4) • v := by
  simp only [linePolynomial,Complex.real_smul]
  push_cast
  ring

theorem LineDeriv.second_bound (h : LineDeriv i f g) (hg : Continuous g)
    (h' : LineDeriv i g b) (hb : Continuous b)
    (hf : ∀ y, ‖f y‖ ≤ M) (hp : 0 ≤ ρ)
    (hi : Integrable (squareStep ρ i b x)) (hz : 0 < z) :
    z^2 * ‖b x‖ ≤ 24*M + 12*z^(2+ρ)*√(squareTotal ρ i b x) := by
  have hs (t : ℝ) (ht : 0 < t) (ht' : t ≤ z) :
      ‖linePolynomial (g x) (b x) t‖ ≤ 2*M + z^(2+ρ)*√(squareTotal ρ i b x) := by
    let a := f (x+t • axis i) - f x
    let p := linePolynomial (g x) (b x) t
    have ha : ‖a‖ ≤ 2*M := (norm_sub_le _ _).trans
      ((add_le_add (hf _) (hf _)).trans_eq (two_mul _).symm)
    have he : ‖a - p‖ ≤ z^(2+ρ)*√(squareTotal ρ i b x) :=
      (h.second_remainder hg h' hb hp hi ht).trans
        (mul_le_mul_of_nonneg_right (rpow_le_rpow ht.le ht' (by positivity)) (sqrt_nonneg _))
    have hm := norm_sub_le a (a-p)
    rw [sub_sub_cancel] at hm
    exact hm.trans (add_le_add ha he)
  have he := norm_sub_le (linePolynomial (g x) (b x) z)
    ((2:ℝ) • linePolynomial (g x) (b x) (z/2))
  rw [linePolynomial_identity,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Real.norm_ofNat] at he
  linarith [hs z hz le_rfl,hs (z/2) (by positivity) (by linarith)]

end FLRW
