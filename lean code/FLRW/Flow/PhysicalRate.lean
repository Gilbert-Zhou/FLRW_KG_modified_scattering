import FLRW.Analysis.HBound
import FLRW.Flow.Paths

/-! Compare the spectral symbol order with the interpolation rate,
uniformly over the full closed range of output orders. -/
noncomputable section
open Real Set MeasureTheory
namespace FLRW
variable {d : ℕ} {s b r t C δ η : ℝ}

def TopControl (s η A : ℝ) (a : Amplitude d) : Prop :=
  ∀ y ≥ (0:ℝ), HBound s 0 (a y) (A * exp (η*y))

theorem T_rpow_eq (ht : 0 ≤ t) (s : ℝ) : T t ^ s = exp (s * ell t) := by
  rw [ell,Real.rpow_def_of_pos (T_pos ht),mul_comm]

namespace Model
variable (M : Model d)

theorem order_gap (hs : 0 < s) (hr : r ∈ Icc 0 s) :
    0 ≤ 1 - r/s ∧ 1 - r/s ≤ 1 := by
  exact ⟨sub_nonneg.mpr ((div_le_one hs).mpr hr.2),
    sub_le_self _ (div_nonneg hr.1 hs.le)⟩

theorem ρ_order (hs : 0 < s) (hr : r ∈ Icc 0 s) :
    M.ρ s r ≤ M.ν * min (s-r) 2 := by
  have h := order_gap hs hr
  rw [ρ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ M.ν_pos.le
  refine le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) h.1).trans_eq ?_)
    ((mul_le_of_le_one_right (le_min hs.le (by norm_num)) h.2).trans (min_le_right _ _))
  field_simp

theorem scale_error (hs : 0 < s) (hr : r ∈ Icc 0 s) (ht : 0 ≤ t) (hη : 0 ≤ η)
    {A B : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : B ≤ A * exp (η * ell t)) :
    C * T t ^ (-M.ν * min (s-r) 2) * B ≤
      C * A * T t ^ (-M.ρ s r + 3*η) := by
  have hT := T_pos ht
  refine (mul_le_mul_of_nonneg_left hB (by positivity :
    0 ≤ C * T t ^ (-M.ν * min (s-r) 2))).trans ?_
  rw [T_rpow_eq ht,T_rpow_eq ht,mul_mul_mul_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hA)
  apply exp_le_exp.mpr
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [M.ρ_order hs hr]) (ell_nonneg ht)

theorem profile_scale (hs : 0 < s) (hr : r ∈ Icc 0 s) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hδ : δ ∈ Icc (0:ℝ) 1) (η : ℝ) :
    C * δ ^ (1 + M.k * (1-r/s)) * exp (-(M.ρ s r - 3*η) * ell t) ≤
      C * δ * T t ^ (-M.ρ s r + 3*η) := by
  rw [T_rpow_eq ht,show -(M.ρ s r - 3*η) = -M.ρ s r + 3*η by ring]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ hC
  exact rpow_le_self_of_le_one hδ.1 hδ.2
    (le_add_of_nonneg_right (mul_nonneg M.k_pos.le (order_gap hs hr).1))

end Model
end FLRW
