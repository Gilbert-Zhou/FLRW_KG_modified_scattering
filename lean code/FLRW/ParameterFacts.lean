import FLRW.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Time changes, parameter ranges and a nonvanishing resonance. -/
noncomputable section
open Real Set Filter Topology MeasureTheory

namespace FLRW

@[simp] theorem T_zero : T 0 = 1 := by simp [T]
theorem one_le_T {t : ℝ} (ht : 0 ≤ t) : 1 ≤ T t := by simpa [T] using ht
theorem T_pos {t : ℝ} (ht : 0 ≤ t) : 0 < T t := lt_of_lt_of_le zero_lt_one (one_le_T ht)
@[simp] theorem T_time (y : ℝ) : T (time y) = exp y := by unfold T time; ring
@[simp] theorem ell_time (y : ℝ) : ell (time y) = y := by simp [ell]
theorem time_ell {t : ℝ} (ht : 0 ≤ t) : time (ell t) = t := by
  rw [time, ell, Real.exp_log (T_pos ht)]; unfold T; ring
theorem time_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ time y :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr hy)
theorem ell_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ell t := Real.log_nonneg (one_le_T ht)
theorem tendsto_time : Tendsto time atTop atTop := by
  unfold time
  simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) Real.tendsto_exp_atTop
theorem tendsto_T : Tendsto T atTop atTop :=
  tendsto_atTop_add_const_left atTop 1 tendsto_id
theorem tendsto_ell : Tendsto ell atTop atTop := Real.tendsto_log_atTop.comp tendsto_T
theorem hasDerivAt_T (t : ℝ) : HasDerivAt T 1 t := (hasDerivAt_id' t).const_add 1
theorem hasDerivAt_ell {t : ℝ} (ht : 0 ≤ t) : HasDerivAt ell (T t)⁻¹ t := by
  unfold ell
  simpa [one_div] using (hasDerivAt_T t).log (T_pos ht).ne'
theorem hasDerivAt_time (y : ℝ) : HasDerivAt time (exp y) y := (Real.hasDerivAt_exp y).sub_const 1
theorem hasDerivAt_Tpow (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y => T y ^ a) (a * T t ^ (a-1)) t := by
  simpa using (hasDerivAt_T t).rpow_const (p := a) (Or.inl (T_pos ht).ne')

namespace Model
variable {d : ℕ} (M : Model d)
include M

theorem d_ge : 2 ≤ (d : ℝ) := by exact_mod_cast M.dimension
theorem d_pos : 0 < (d : ℝ) := by linarith [M.d_ge]
theorem α_pos : 0 < M.α := by linarith [M.expansion]
theorem h_pos : 0 < M.h := half_pos (mul_pos M.d_pos M.α_pos)
theorem σ_pos : 0 < M.σ := by unfold σ; linarith [M.expansion]
theorem ν_pos : 0 < M.ν := lt_min (sub_pos.mpr M.expansion) (by norm_num)
theorem ν_le_half : M.ν ≤ 1/2 := min_le_right _ _
theorem ν_le_expansion : M.ν ≤ M.α - 1/2 := min_le_left _ _
theorem β_pos : 0 < M.β := mul_pos M.h_pos M.k_pos
theorem θ_pos : 0 < M.θ := lt_min M.k_pos zero_lt_one

theorem pc_eq : M.pc = 1 + 1 / M.h := by
  unfold pc h
  rw [div_div_eq_mul_div]; ring

theorem β_sub_one : M.β - 1 = M.h * (M.p - M.pc) := by
  rw [M.pc_eq, β, k]
  have hh := M.h_pos.ne'
  field_simp
  ring

theorem β_eq_one_iff : M.β = 1 ↔ M.p = M.pc := by
  rw [← sub_eq_zero, M.β_sub_one, mul_eq_zero, or_iff_right M.h_pos.ne', sub_eq_zero]

theorem one_lt_β_iff : 1 < M.β ↔ M.pc < M.p := by
  rw [← sub_pos, M.β_sub_one, mul_pos_iff_of_pos_left M.h_pos, sub_pos]

theorem β_le_one_iff : M.β ≤ 1 ↔ M.p ≤ M.pc :=
  by simpa only [not_lt] using not_congr M.one_lt_β_iff

theorem pc_lt : M.pc < 1 + 4 / (d : ℝ) := by
  have hd := M.d_pos
  have ha := M.α_pos
  unfold pc
  apply add_lt_add_right
  field_simp
  linarith [M.expansion]

theorem ρ_pos {s r : ℝ} (hs : 0 < s) (hr : r < s) : 0 < M.ρ s r :=
  mul_pos (mul_pos M.ν_pos (lt_min hs (by norm_num))) (sub_pos.mpr ((div_lt_one hs).mpr hr))

theorem ρ_anti {s r b : ℝ} (hs : 0 < s) (hr : r ≤ b) : M.ρ s b ≤ M.ρ s r := by
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right hr hs.le) _)
    (mul_pos M.ν_pos (lt_min hs (by norm_num))).le

theorem ρ_zero_le_one {s : ℝ} (hs : 0 < s) : M.ρ s 0 ≤ 1 := by
  simp only [ρ, zero_div, sub_zero, mul_one]
  calc
    _ ≤ (1/2 : ℝ) * 2 := mul_le_mul M.ν_le_half (min_le_right _ _)
      (le_min hs.le (by norm_num)) (by norm_num)
    _ = _ := by norm_num

theorem cosPower_continuous : Continuous (fun x : ℝ => cos x ^ (M.p+1)) :=
  continuous_cos.rpow_const (fun _ => Or.inr (by linarith [M.power]))

theorem cosPower_integrable :
    IntervalIntegrable (fun x : ℝ => cos x ^ (M.p+1)) volume 0 (π/2) :=
  M.cosPower_continuous.intervalIntegrable _ _

theorem cosPower_pos : 0 < ∫ u in (0:ℝ)..π/2, cos u ^ (M.p+1) := by
  apply intervalIntegral.integral_pos (by positivity) M.cosPower_continuous.continuousOn
  · intro x hx
    exact Real.rpow_nonneg (cos_nonneg_of_mem_Icc
      ⟨le_trans (by linarith [Real.pi_pos]) hx.1.le, hx.2⟩) _
  · exact ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩

theorem κ_ne_zero : M.κ ≠ 0 :=
  mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) M.coupling)
    (mul_pos Real.pi_pos M.mass).ne') M.cosPower_pos.ne'

end Model
end FLRW
