import FLRW.Band.FirstEnergy
import FLRW.Periodic.Average

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}

/-- The scalar frequency and its product with the fast time scale. -/
def oscScale (M : Model d) (j : ℕ) (y : ℝ) := freq j ^ 2 * exp (-M.σ*y)
def speedScale (M : Model d) (j : ℕ) (y : ℝ) := freq j ^ 2 * exp (-(2*M.α)*y)

lemma firstTime_pos (M : Model d) (hj : 1 ≤ j) : 0 < M.firstTime j :=
  div_pos (log_pos (lt_of_lt_of_le (by norm_num [freq] : 1 < freq 1)
    (freq_mono hj))) M.α_pos

lemma oscScale_pos (M : Model d) (j : ℕ) (y : ℝ) : 0 < M.oscScale j y := by
  have := freq_pos j
  unfold oscScale
  positivity

lemma speedScale_pos (M : Model d) (j : ℕ) (y : ℝ) : 0 < M.speedScale j y := by
  have := freq_pos j
  unfold speedScale
  positivity

lemma oscScale_deriv (M : Model d) (j : ℕ) (y : ℝ) :
    HasDerivAt (M.oscScale j) (-M.σ*M.oscScale j y) y := by
  have h := ((hasDerivAt_id' y).const_mul (-M.σ)).exp.const_mul (freq j ^ 2)
  rw [mul_one,mul_comm (exp _),mul_left_comm] at h
  exact h

lemma speedScale_deriv (M : Model d) (j : ℕ) (y : ℝ) :
    HasDerivAt (M.speedScale j) (-(2*M.α)*M.speedScale j y) y := by
  have h := ((hasDerivAt_id' y).const_mul (-(2*M.α))).exp.const_mul (freq j ^ 2)
  rw [mul_one,mul_comm (exp _),mul_left_comm] at h
  exact h

lemma speed_osc (M : Model d) (j : ℕ) (y : ℝ) :
    exp (-y) * M.oscScale j y = M.speedScale j y := by
  rw [oscScale,speedScale,mul_left_comm,← exp_add,σ]
  congr 2
  ring

lemma speedScale_eq (M : Model d) (j : ℕ) (y : ℝ) :
    M.speedScale j y = (M.speed (time y)*freq j)^2 := by
  rw [speedScale,speed_time,mul_pow,← exp_nat_mul,mul_comm]
  push_cast
  congr 2
  ring

lemma oscScale_end (M : Model d) (j : ℕ) : M.oscScale j (M.transition j) = 1 := by
  rw [oscScale,transition,neg_mul,mul_div_cancel₀ _ M.σ_pos.ne',exp_neg,show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_nat_mul,
    exp_log (freq_pos j),mul_inv_cancel₀ (by have := freq_pos j; positivity)]

lemma speedScale_start (M : Model d) (j : ℕ) : M.speedScale j (M.firstTime j) = 1 := by
  rw [speedScale_eq,speed_time,firstTime,mul_div_cancel₀ _ M.α_pos.ne',exp_neg,
    exp_log (freq_pos j),inv_mul_cancel₀ (freq_pos _).ne',one_pow]

lemma oscScale_ge (M : Model d) (h : y ≤ M.transition j) : 1 ≤ M.oscScale j y := by
  rw [← M.oscScale_end j]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr M.σ_pos.le))) (sq_nonneg _)

lemma speedScale_le (M : Model d) (h : M.firstTime j ≤ y) : M.speedScale j y ≤ 1 := by
  rw [← M.speedScale_start j]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (by have := M.α_pos; positivity)))) (sq_nonneg _)

end FLRW.Model
