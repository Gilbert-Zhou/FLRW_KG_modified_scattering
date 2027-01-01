import FLRW.Push.Axis
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
open FLRW MeasureTheory Filter Topology Real
open scoped FourierTransform
#check Measure.withDensity_rnDeriv_eq
#check Measure.integrable_toReal_rnDeriv
#check integral_withDensity_eq_integral_toReal_smul₀
#check integral_map
#check withDensity_apply_eq_zero'
#check isFiniteMeasure_withDensity
#check Real.fourier_real_eq_integral_exp_smul
#check atTop_le_cocompact
#check Measure.AbsolutelyContinuous.mk
#print axioms Measure.withDensity_rnDeriv_eq
#print axioms Measure.integrable_toReal_rnDeriv
#print axioms integral_withDensity_eq_integral_toReal_smul₀
#print axioms integral_map
#print axioms withDensity_apply_eq_zero'
#print axioms isFiniteMeasure_withDensity
#print axioms Real.fourier_real_eq_integral_exp_smul
#print axioms atTop_le_cocompact
#print axioms Measure.AbsolutelyContinuous.mk
-- The trial with the explicit finiteness hypothesis is in FourierRN.lean.
