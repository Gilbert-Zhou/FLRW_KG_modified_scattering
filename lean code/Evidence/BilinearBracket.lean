import FLRW.Bilinear.Base
import Mathlib.Analysis.MeanInequalitiesPow
open Filter Real MeasureTheory FLRW Set
#check Real.rpow_add_le_add_rpow
#print axioms Real.rpow_add_le_add_rpow
example {a ρ : ℝ} (h : ρ ∈ Icc (0:ℝ) 1) :
    (1+a^2)^ρ ≤ 1+|a|^(2*ρ) := by
  have he := Real.rpow_add_le_add_rpow zero_le_one (sq_nonneg |a|) h.1 h.2
  rw [one_rpow,← Real.rpow_natCast_mul (abs_nonneg _),Nat.cast_ofNat,sq_abs] at he
  exact he
