import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory Real Filter Topology
#check Measure.integral_comp_mul_right
#check integrable_comp_mul_right_iff
#check intervalIntegral.integrableOn_Ioo_rpow_iff
#check integrableOn_Ioi_rpow_of_lt
#check IntegrableOn.comp_neg_Iio
#check integrable_prod_iff
#check integrable_prod_iff'
#check integral_integral_swap
#check integral_pos_iff_support_of_nonneg
#print axioms Measure.integral_comp_mul_right
#print axioms integrable_comp_mul_right_iff
#print axioms intervalIntegral.integrableOn_Ioo_rpow_iff
#print axioms integrableOn_Ioi_rpow_of_lt
#print axioms IntegrableOn.comp_neg_Iio
#print axioms integrable_prod_iff
#print axioms integrable_prod_iff'
#print axioms integral_integral_swap
#print axioms integral_pos_iff_support_of_nonneg
example (a : ℝ) (f : ℝ → ℝ) : (∫ x, f (x*a)) = |a|⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_mul_right,abs_inv,smul_eq_mul]

example (f : ℝ → ℝ → ℝ)
    (h : Integrable (Function.uncurry f) (volume.prod volume)) :
    (∫ x, ∫ y, f x y) = ∫ y, ∫ x, f x y := integral_integral_swap h
