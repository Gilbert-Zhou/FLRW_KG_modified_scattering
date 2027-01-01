import FLRW.Bilinear.Base
open Filter Real MeasureTheory FLRW Set
open scoped ENNReal
#check ContinuousOn.measurable_piecewise
#print axioms ContinuousOn.measurable_piecewise
example {d : ℕ} {F : Space d → ℂ} {s : Set (Space d)} (hs : MeasurableSet s)
    (hf : ContinuousOn F s) (hg : ContinuousOn F sᶜ) : Measurable F := by
  classical
  simpa only [Set.piecewise_same] using hf.measurable_piecewise hg hs
