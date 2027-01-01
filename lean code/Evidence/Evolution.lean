import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.Bounded.Normed
open Real Set MeasureTheory
#check integrableOn_exp_mul_Ioi
#check integral_exp_mul_Ioi
#check BoundedContinuousFunction.dist_le_iff_of_nonempty
#check BoundedContinuousFunction.dist_coe_le_dist
#check BoundedContinuousFunction.lipschitz_eval_const
#check BoundedContinuousFunction.ofNormedAddCommGroup
#check intervalIntegral.integral_Iic_sub_Iic
#check intervalIntegral.integral_Iic_add_Ioi
#check MeasureTheory.Integrable.continuous_primitive
#print axioms integrableOn_exp_mul_Ioi
#print axioms integral_exp_mul_Ioi
#print axioms BoundedContinuousFunction.dist_le_iff_of_nonempty
#print axioms BoundedContinuousFunction.dist_coe_le_dist
#print axioms BoundedContinuousFunction.lipschitz_eval_const
#print axioms BoundedContinuousFunction.ofNormedAddCommGroup
#print axioms intervalIntegral.integral_Iic_sub_Iic
#print axioms intervalIntegral.integral_Iic_add_Ioi
#print axioms MeasureTheory.Integrable.continuous_primitive
example {β : ℝ} (h : 1 < β) (z : ℝ) :
    IntegrableOn (fun t => exp ((1-β)*t)) (Ioi z) := integrableOn_exp_mul_Ioi (sub_neg.mpr h) z
