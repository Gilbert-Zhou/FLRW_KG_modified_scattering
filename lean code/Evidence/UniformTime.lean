import FLRW.Critical.BackwardGlobal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Filter Topology MeasureTheory
#check Metric.tendstoUniformlyOn_iff
#check TendstoUniformlyOn.continuousOn
#check TendstoUniformlyOn.mono
#check TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
#print axioms Metric.tendstoUniformlyOn_iff
#print axioms TendstoUniformlyOn.continuousOn
#print axioms TendstoUniformlyOn.mono
#print axioms TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
example {d : ℕ} {x y : ℝ} {a : FLRW.Amplitude d} {A : ℕ → FLRW.Amplitude d}
    (hc : ∀ᶠ n in atTop, ContinuousOn (A n) (uIcc x y))
    (h : TendstoUniformlyOn A a atTop (uIcc x y)) :
    Tendsto (fun n => ∫ t in x..y, A n t) atTop (𝓝 (∫ t in x..y, a t)) :=
  h.tendsto_intervalIntegral_of_continuousOn hc
