import FLRW.Dyadic.Weight

noncomputable section
open Real Set Filter Topology
namespace FLRW.Dyadic
variable {s r a b x y : ℝ}

lemma W_ratio (hx : 1 ≤ x) (hy : x ≤ y) (s r : ℝ) :
    W s r y / W s r x ≤ (y/x)^s * (1+log (y/x))^(max r 0) := by
  rw [W,W,mul_div_mul_comm,← div_rpow (zero_le_one.trans (hx.trans hy)) (zero_le_one.trans hx)]
  have hx0 := zero_lt_one.trans_le hx
  have hy0 := hx0.trans_le hy
  exact mul_le_mul_of_nonneg_left (log_ratio hx hy r) (by positivity)

theorem upper (ha : s < a) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      W s r y ≤ C * (y/x)^a * W s r x := by
  obtain ⟨C,hc,hC⟩ := logWeight_le_power (sub_pos.mpr ha) (max r 0)
  refine ⟨C,hc,?_⟩
  intro x y hx hy
  have hx0 := zero_lt_one.trans_le hx
  have hxy := (one_le_div hx0).mpr hy
  have hp := zero_lt_one.trans_le hxy
  apply (div_le_iff₀ (W_pos hx _ _)).mp
  refine (W_ratio hx hy s r).trans ((mul_le_mul_of_nonneg_left (hC _ hxy)
    (rpow_nonneg hp.le _)).trans_eq ?_)
  rw [mul_left_comm,← rpow_add hp,add_sub_cancel]

theorem lower (hb : b < s) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      W s r x ≤ C * (y/x)^(-b) * W s r y := by
  obtain ⟨C,hc,hC⟩ := upper (neg_lt_neg hb) (-r)
  refine ⟨C,hc,?_⟩
  intro x y hx hy
  have hh := hC x y hx hy
  rw [W_neg hx,W_neg (hx.trans hy),← div_eq_mul_inv,inv_eq_one_div,
    div_le_div_iff₀ (W_pos (hx.trans hy) _ _) (W_pos hx _ _),one_mul] at hh
  exact hh

lemma dyadic_index (hx : 1 ≤ x) :
    ∃ n : ℕ, freq n ≤ x ∧ x < freq (n+1) := exists_nat_pow_near hx (by norm_num)

end FLRW.Dyadic
