import FLRW.Taylor.Orders

/-! Normalise the two different losses before bounding the high-order phase. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Taylor
variable {S γ K Y H A B Z : ℝ}

lemma remSum_scale (S H : ℝ) : remSum S H = remSum S 1 * H^2 := by
  unfold remSum remCost
  ring

lemma remSum_nn (S : ℝ) : 0 ≤ remSum S 1 := by
  have := moment_nn firstError S
  unfold remSum remCost
  positivity

lemma maxBound_nn (h : Orders S γ) (hs : 2 ≤ S) : 0 ≤ maxBound S 1 :=
  mul_nonneg (maxCost_pos h.one).le (mul_nonneg (gnTwo_pos hs h.upper).le (sq_nonneg _))

lemma maxBound_scale (S H : ℝ) : maxBound S H = maxBound S 1 * H^2 := by
  unfold maxBound
  ring

lemma rate_compare (h : Orders S γ) (hs : 2 ≤ S) (hy : 0 < Y)
    (hh : Y^S * H^2 ≤ Z) (hb : Y^(2*S) * B ≤ A * Z) :
    rateCost S Y B (maxBound S H) ≤ rateCost S 1 A (maxBound S 1) * Z := by
  have hm := maxBound_nn h hs
  unfold rateCost
  rw [mul_rpow (by norm_num) hy.le, mul_rpow (by norm_num : (0:ℝ) ≤ 36) hy.le,
    mul_one,mul_one,maxBound_scale S H,mul_assoc (2^(2*S)),add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_assoc (6^(2*S)),mul_assoc (6^(2*S)),mul_assoc (36^S),mul_assoc (36^S),
    mul_left_comm (Y^S)]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hm) (by positivity))

lemma extra_compare (h : Orders S γ) (hy : 0 < Y)
    (h1 : Y^2 * H^2 ≤ Z) (h2 : Y^S * H^2 ≤ Z) (hb : Y^(2*S) * B ≤ A * Z) :
    extra S γ Y H B ≤ extra S γ 1 1 A * Z := by
  unfold extra
  split
  · rw [remSum_scale S H,one_pow,one_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 (remSum_nn S)
  next hs =>
    rw [highExtra,highExtra,mul_assoc]
    exact mul_le_mul_of_nonneg_left (rate_compare h (not_lt.mp hs) hy h2 hb)
      (splitCost_pos h.mixed (zero_lt_one.trans h.one)).le

lemma extra_nn (h : Orders S γ) (hb : 0 ≤ B) : 0 ≤ extra S γ 1 1 B := by
  unfold extra
  split
  · exact mul_nonneg (sq_nonneg _) (remSum_nn _)
  next hs =>
    have := maxBound_nn h (not_lt.mp hs)
    have := splitCost_pos h.mixed (zero_lt_one.trans h.one)
    unfold highExtra rateCost
    positivity

end FLRW.Taylor
