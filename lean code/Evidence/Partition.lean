import FLRW.Analysis.SobolevLp
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
open FLRW Set Real
open scoped ContDiff
#check ContDiffBump.neg
#check ContDiffBump.one_of_mem_closedBall
#check ContDiffBump.zero_of_le_dist
#check ContDiffBump.contDiff
#check HasCompactSupport.exists_bound_iteratedFDeriv
#check hasSum_iff_tendsto_nat_of_nonneg
#print axioms ContDiffBump.neg
#print axioms ContDiffBump.one_of_mem_closedBall
#print axioms ContDiffBump.zero_of_le_dist
#print axioms ContDiffBump.contDiff
#print axioms HasCompactSupport.exists_bound_iteratedFDeriv
#print axioms hasSum_iff_tendsto_nat_of_nonneg
example {d : ℕ} (f : ContDiffBump (0 : Space d)) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C :=
  f.hasCompactSupport.exists_bound_iteratedFDeriv f.contDiff k
