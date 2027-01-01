import FLRW.Smoothing.Symbol
import Mathlib.Probability.Distributions.Gaussian.Multivariate

noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace FLRW.Smoothing
variable {d : ℕ} {M : ℝ} {u : CField d}

theorem char_symbol (ε : ℝ) (ξ : Space d) :
    (∫ x, phasor (inner ℝ ξ (ε • x)) ∂stdGaussian (Space d)) = symbol ε ξ := by
  have he (x : Space d) : inner ℝ ξ (ε • x) = inner ℝ x (ε • ξ) := by
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm]
  simp_rw [he]
  have h := charFun_stdGaussian (ε • ξ)
  rw [charFun_apply,norm_smul,Real.norm_eq_abs] at h
  rw [symbol,Complex.ofReal_exp]
  refine h.trans ?_
  rw [← Complex.ofReal_pow,mul_pow,sq_abs]
  push_cast
  rfl

theorem heat_mean (ε : ℝ) (u : CField d) :
    heat ε u = ∫ x, move (ε • x) u ∂stdGaussian (Space d) :=
  by
    apply FT.injective
    rw [heat,FT.apply_symm_apply]
    have hc : Continuous (fun x : Space d => ε • x) := by fun_prop
    exact (mean_ft (μ := stdGaussian (Space d)) hc u (symbol_bound d ε) (char_symbol ε)).symm

theorem heat_ball (hu : u ∈ ball d M) (ε : ℝ) : heat ε u ∈ ball d M := by
  rw [heat_mean]
  have hc : Continuous (fun x : Space d => ε • x) := by fun_prop
  exact ball_mean (μ := stdGaussian (Space d)) (F := fun x => ε • x) hu
    (orb_integrable (stdGaussian (Space d)) hc u)

end FLRW.Smoothing
