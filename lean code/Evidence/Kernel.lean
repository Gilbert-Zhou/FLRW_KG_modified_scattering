import FLRW.Partition.Project
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
open Set FLRW MeasureTheory Real
open scoped ContDiff FourierTransform
#check ContinuousLinearMap.norm_iteratedFDeriv_comp_left
#check tsupport_iteratedFDeriv_subset
#check norm_iteratedFDeriv_zero
#check Real.pow_mul_norm_iteratedFDeriv_fourier_le
#check VectorFourier.fourierIntegral_continuous
#check Real.fourier_eq'
#check Real.fourierInv_eq'
#check Real.fourierInv_eq_fourier_comp_neg
#check Continuous.fourierInv_fourier_eq
#check integrable_one_add_norm
#check Measure.integral_comp_smul
#print axioms ContinuousLinearMap.norm_iteratedFDeriv_comp_left
#print axioms tsupport_iteratedFDeriv_subset
#print axioms norm_iteratedFDeriv_zero
#print axioms Real.pow_mul_norm_iteratedFDeriv_fourier_le
#print axioms VectorFourier.fourierIntegral_continuous
#print axioms Real.fourier_eq'
#print axioms Real.fourierInv_eq'
#print axioms Real.fourierInv_eq_fourier_comp_neg
#print axioms Continuous.fourierInv_fourier_eq
#print axioms integrable_one_add_norm
#print axioms Measure.integral_comp_smul
example {d : ℕ} (f : Space d → ℂ) (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf
