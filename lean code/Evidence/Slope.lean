import Mathlib.Analysis.Calculus.DSlope
open Filter Topology
#check dslope
#check continuousAt_dslope_same
#check continuousAt_dslope_of_ne
#check dslope_same
#check dslope_of_ne
#check sub_smul_dslope
#print axioms dslope
#print axioms continuousAt_dslope_same
#print axioms continuousAt_dslope_of_ne
#print axioms dslope_same
#print axioms dslope_of_ne
#print axioms sub_smul_dslope
example (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0) :
    ContinuousAt (dslope f 0) 0 := continuousAt_dslope_same.mpr hf

example (f : ℝ → ℝ) (a : ℝ) :
    (a:ℝ) * dslope f 0 a = f a - f 0 := by
  simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 a
