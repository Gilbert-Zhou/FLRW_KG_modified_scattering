import FLRW.Moment.Shifted
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
open Real FLRW MeasureTheory
open scoped SchwartzMap ContDiff FourierTransform
#check HasCompactSupport.toSchwartzMap
#check SchwartzMap.integrable
#check SchwartzMap.fourierTransformCLM
#check MeasureTheory.Integrable.mul_prod
#check MeasureTheory.integral_integral_swap
#print axioms HasCompactSupport.toSchwartzMap
#print axioms SchwartzMap.integrable
#print axioms SchwartzMap.fourierTransformCLM
#print axioms MeasureTheory.Integrable.mul_prod
#print axioms MeasureTheory.integral_integral_swap
example {d : ℕ} (φ : Space d → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (𝓕 φ) :=
  (𝓕 (hc.toSchwartzMap hs)).integrable
