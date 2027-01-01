import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set
#check intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
#check intervalIntegral.integral_hasDerivAt_right
#check intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
#print axioms intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
#print axioms intervalIntegral.integral_hasDerivAt_right
#print axioms intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
example (F : ℝ × ℝ → ℝ) (h : Continuous F) :
    Continuous fun p : ℝ × ℝ => ∫ t in (0:ℝ)..p.1, F (t,p.2) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℝ × ℝ => fun t => F (t,p.2))
    (h.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) continuous_fst
