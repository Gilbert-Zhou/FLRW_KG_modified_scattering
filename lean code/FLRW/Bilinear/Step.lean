import FLRW.Bilinear.Base

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

lemma first_step (ha : 0 < A) (hb : 0 < B) (D z : ℝ) :
    |z| * B ≤ A*(|z| * speed A B D) := by
  have h := mul_le_mul_of_nonneg_left (le_max_left (B/A) (D/B)) (abs_nonneg z)
  rw [speed]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h ha.le)
  field_simp

lemma second_step (hb : 0 < B) (A D z : ℝ) :
    |z| * D ≤ B*(|z| * speed A B D) := by
  have h := mul_le_mul_of_nonneg_left (le_max_right (B/A) (D/B)) (abs_nonneg z)
  rw [speed]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hb.le)
  field_simp

lemma taylor_step (ha : 0 < A) (hb : 0 < B) (h : |z| * speed A B D ≤ 1) :
    |z| * B + 2*|z|^2*D ≤ 3*A*(|z| * speed A B D) := by
  have h₁ := first_step ha hb D z
  have h₂ := (second_step hb A D z).trans (mul_le_of_le_one_right hb.le h)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (abs_nonneg z)]

lemma step_abs (hb : 0 < B) (h₁ : L ≤ 2*B) (h₂ : L ≤ 2*|z| * D) :
    L ≤ 2*B*min 1 (|z| * speed A B D) := by
  rcases le_total 1 (|z| * speed A B D) with h|h
  · rwa [min_eq_left h,mul_one]
  rw [min_eq_right h]
  linarith only [second_step hb A D z,h₂]

lemma derivative_power (he : e ∈ Icc (0:ℝ) 1) (ha : 0 < A) :
    (A/2)^(e-2) ≤ 4*A^(e-2) := by
  rw [div_rpow ha.le (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),mul_comm]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show -(e-2) ≤ 2 by linarith [he.1])).trans_eq (by rw [rpow_two];norm_num)) (by positivity)

end FLRW.Bilinear
