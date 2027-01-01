import FLRW.Critical.PeakContinuity
open Set
#check IsCompact.exists_isLeast
#check IsCompact.exists_isGreatest
#check intermediate_value_Icc
#check intermediate_value_Icc'
#print axioms IsCompact.exists_isLeast
#print axioms IsCompact.exists_isGreatest
#print axioms intermediate_value_Icc
#print axioms intermediate_value_Icc'
example {f : ℝ → ℝ} {x y L : ℝ} (h : x ≤ y) (hf : ContinuousOn f (Icc x y))
    (hL : f x ≤ L) (hR : L ≤ f y) : ∃ z ∈ Icc x y, f z = L :=
  intermediate_value_Icc h hf (show L ∈ Icc (f x) (f y) from ⟨hL,hR⟩)
