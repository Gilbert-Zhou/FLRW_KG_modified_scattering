import FLRW.Push.Axis
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
open FLRW MeasureTheory Filter Topology Real
open scoped FourierTransform
#check Measure.rnDeriv_lt_top
#check integral_withDensity_eq_integral_toReal_smul
#print axioms Measure.rnDeriv_lt_top
#print axioms integral_withDensity_eq_integral_toReal_smul
example {ν : Measure ℝ} [IsFiniteMeasure ν] (ha : ν ≪ volume) (g : ℝ → ℂ) :
    (∫ t, g t ∂ν) = ∫ t, (ν.rnDeriv volume t).toReal • g t := by
  have h := integral_withDensity_eq_integral_toReal_smul
    (μ:=volume) (Measure.measurable_rnDeriv ν volume) (Measure.rnDeriv_lt_top ν volume) g
  rwa [Measure.withDensity_rnDeriv_eq ν volume ha] at h
