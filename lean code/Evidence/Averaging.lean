import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
open MeasureTheory Filter Topology Set
#check hasFDerivAt_integral_of_dominated_of_fderiv_le''
#check Function.Periodic.intervalIntegral_add_eq_add
#check intervalIntegral.continuous_parametric_primitive_of_continuous
#print axioms hasFDerivAt_integral_of_dominated_of_fderiv_le''
#print axioms Function.Periodic.intervalIntegral_add_eq_add
#print axioms intervalIntegral.continuous_parametric_primitive_of_continuous
example (a b z : ℝ) : HasFDerivAt (fun x : ℝ => ∫ _ in a..b, x)
    (∫ _ in a..b, ContinuousLinearMap.id ℝ ℝ) z := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun x _ => x) (F' := fun _ _ => ContinuousLinearMap.id ℝ ℝ)
    (bound := fun _ => 1) univ_mem ?_ intervalIntegrable_const ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun _ => continuous_const.aestronglyMeasurable
  · exact continuous_const.aestronglyMeasurable
  · exact Eventually.of_forall fun _ _ _ => le_of_eq (ContinuousLinearMap.norm_id)
  · exact Eventually.of_forall fun _ x _ => hasFDerivAt_id x
