import FLRW.Linear.Tails
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open MeasureTheory Filter Topology Real Set

namespace FLRW.Volterra

variable {C t : ℝ}

def major (C : ℝ) (n : ℕ) (t : ℝ) : ℝ := (C / T t)^n / (n.factorial : ℝ)
def integrand (C : ℝ) (n : ℕ) (t : ℝ) : ℝ := C * (T t)⁻¹ ^ 2 * major C n t

@[simp] theorem major_zero (C t : ℝ) : major C 0 t = 1 := by simp [major]
theorem major_nonneg (hC : 0 ≤ C) (ht : 0 ≤ t) (n : ℕ) : 0 ≤ major C n t :=
  div_nonneg (pow_nonneg (div_nonneg hC (T_pos ht).le) n) (by positivity)

theorem major_le (hC : 0 ≤ C) (ht : 0 ≤ t) (n : ℕ) :
    major C n t ≤ C ^ n / (n.factorial : ℝ) := by
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hC (T_pos ht).le) (div_le_self hC (one_le_T ht)) n)
    (by positivity)

theorem major_sum (C t : ℝ) : HasSum (fun n => major C n t) (exp (C / T t)) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial _).hasSum

theorem integrand_eq (C : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    integrand C n t =
      (C ^ (n+1) / (n.factorial : ℝ)) * T t ^ (-((n:ℝ)+1)-1) := by
  have hT := T_pos ht
  rw [integrand, major, show -((n:ℝ)+1)-1 = -((n:ℝ)+2) by ring,
    Real.rpow_neg hT.le, Real.rpow_add hT, Real.rpow_natCast, Real.rpow_two, div_pow,
    pow_succ]
  ring

theorem integrand_integrable (C : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    IntegrableOn (integrand C n) (Ioi t) volume := by
  apply ((integrableOn_Tpow (show -((n:ℝ)+1)-1 < -1 by linarith [(Nat.cast_nonneg (α := ℝ) n)])
    ht).const_mul (C ^ (n+1) / (n.factorial : ℝ))).congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with y hy
  exact (integrand_eq C n (ht.trans (le_of_lt (show t < y from hy)))).symm

theorem integral_integrand (C : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    (∫ y in Ioi t, integrand C n y) = major C (n+1) t := by
  have hT := T_pos ht
  calc
    _ = ∫ y in Ioi t, (C^(n+1) / (n.factorial:ℝ)) * T y ^ (-((n:ℝ)+1)-1) :=
      setIntegral_congr_fun measurableSet_Ioi
        fun y hy => integrand_eq C n (ht.trans (le_of_lt (show t < y from hy)))
    _ = _ := by
      rw [integral_const_mul, integral_Tpow (by positivity : 0 < (n:ℝ)+1) ht,
        major,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.rpow_neg hT.le,
        Real.rpow_add hT,Real.rpow_natCast,Real.rpow_one,div_pow,pow_succ,pow_succ]
      field_simp
      <;> ring

theorem summable_major (C t B : ℝ) : Summable (fun n => major C n t * B) :=
  (major_sum C t).summable.mul_right B

theorem exp_bound (hC : 0 ≤ C) (ht : 0 ≤ t) :
    exp (C / T t) ≤ exp C := Real.exp_le_exp.mpr (div_le_self hC (one_le_T ht))

end FLRW.Volterra
