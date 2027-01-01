import FLRW.Taylor.ScaleCosts

noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Taylor
variable {S γ K Y H A B A' B' Z : ℝ}

lemma bound_nn (h : Orders S γ) (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ bound S γ K 1 1 A B := by
  have := splitCost_pos h.upper h.lower
  have := moment_nn third S
  have := extra_nn h hb
  unfold bound jetCost
  positivity

lemma bound_compare (h : Orders S γ) (hy : 0 < Y)
    (h1 : Y^2 * H^2 ≤ Z) (h2 : Y^S * H^2 ≤ Z)
    (ha : Y^(2*S) * A ≤ A' * Z) (hb : Y^(2*S) * B ≤ B' * Z) :
    bound S γ K Y H A B ≤ bound S γ K 1 1 A' B' * Z := by
  have hc := splitCost_pos h.upper h.lower
  have hh : splitCost S 3 (1+γ) * (6*Y)^(2*S) * A ≤
      splitCost S 3 (1+γ) * (6*1)^(2*S) * A' * Z := by
    rw [mul_rpow (by norm_num) hy.le,mul_one,← mul_assoc]
    convert mul_le_mul_of_nonneg_left ha
      (by positivity : 0 ≤ splitCost S 3 (1+γ) * 6^(2*S)) using 1 <;> ring
  have ht : Y^2 * (moment third S * H^2) ≤ 1^2 * (moment third S * 1^2) * Z := by
    rw [mul_left_comm,one_pow,one_mul,mul_one]
    exact mul_le_mul_of_nonneg_left h1 (moment_nn ..)
  unfold bound jetCost
  have he := extra_compare h hy h1 h2 hb
  have hp := add_le_add (mul_le_mul_of_nonneg_left (add_le_add ht hh) (by norm_num : (0:ℝ) ≤ 2)) he
  convert mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (14*K)^2 * 2) using 1 <;> ring

lemma tame_compare (h : Orders S γ) (hy : 1 ≤ Y) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    bound S γ K Y H (A*H^2) (B*H^2) ≤
      bound S γ K 1 1 A B * (Y^(2*S) * H^2) := by
  have hs := h.one
  refine bound_compare h (zero_lt_one.trans_le hy) ?_ ?_ ?_ ?_
  · rw [← rpow_two]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hy (by linarith)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hy (by linarith)) (sq_nonneg _)
  · exact le_of_eq (by ring)
  exact le_of_eq (by ring)

end FLRW.Taylor
