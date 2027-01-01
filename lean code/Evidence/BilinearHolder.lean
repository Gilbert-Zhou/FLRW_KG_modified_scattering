import FLRW.Taylor.Orders
open Filter Real MeasureTheory FLRW
open scoped ENNReal
#check ENNReal.lintegral_mul_norm_pow_le
#check ENNReal.ofReal_rpow_of_nonneg
#print axioms ENNReal.lintegral_mul_norm_pow_le
#print axioms ENNReal.ofReal_rpow_of_nonneg
example {d : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    {u v : Space d → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ x, u x ^ (1-a) * v x ^ a ≤ (∫⁻ x, u x) ^ (1-a) * (∫⁻ x, v x) ^ a :=
  ENNReal.lintegral_mul_norm_pow_le hu.aemeasurable hv.aemeasurable
    (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel _ _)
