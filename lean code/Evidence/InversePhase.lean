import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
#check Real.norm_exp_I_mul_ofReal_sub_one_le
#print axioms Real.norm_exp_I_mul_ofReal_sub_one_le
example {x : ℝ} : ‖Complex.exp (↑x * Complex.I) - 1‖ ≤ |x| := by
  rw [mul_comm, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
