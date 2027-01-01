import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Convex.Integral
import FLRW.Analysis.Translation
open MeasureTheory ProbabilityTheory FLRW
#check charFun_stdGaussian
#check charFun_apply
#check Convex.integral_mem
#check integral_inner
#check L2.inner_def
#print axioms charFun_stdGaussian
#print axioms charFun_apply
#print axioms Convex.integral_mem
#print axioms integral_inner
#print axioms L2.inner_def
example {d : ℕ} (ξ : Space d) :
    (∫ x, phasor (inner ℝ x ξ) ∂stdGaussian (Space d)) =
      (↑(Real.exp (-‖ξ‖^2/2)) : ℂ) := by
  have h := charFun_stdGaussian ξ
  rw [charFun_apply] at h
  rw [Complex.ofReal_exp]
  push_cast
  exact h
example {d : ℕ} {A : Set (CField d)} (h : Convex ℝ A) (hc : IsClosed A)
    (u : CField d) (ht : ∀ x, move x u ∈ A) :
    (∫ x, move x u ∂stdGaussian (Space d)) ∈ A :=
  h.integral_mem hc (.of_forall ht)
    ((integrable_const ‖u‖).mono' (move_continuous u).aestronglyMeasurable
      (.of_forall fun x => ((move x).norm_map u).le))
