import FLRW.Spaces
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! The exact logarithmic weight in (1.8). No replacement by dyadic weights. -/
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace FLRW

variable {d : ℕ}

theorem one_le_bracket (ξ : Space d) : 1 ≤ bracket ξ :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
theorem bracket_pos (ξ : Space d) : 0 < bracket ξ :=
  zero_lt_one.trans_le (one_le_bracket ξ)
theorem norm_le_bracket (ξ : Space d) : ‖ξ‖ ≤ bracket ξ := by
  rw [bracket, Real.le_sqrt (norm_nonneg _) (by positivity)]
  linarith
theorem bracket_le_add (ξ : Space d) : bracket ξ ≤ 1 + ‖ξ‖ := by
  rw [bracket, Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [norm_nonneg ξ]⟩
theorem bracket_sq (ξ : Space d) : bracket ξ ^ 2 = 1 + ‖ξ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_logWeight (ξ : Space d) : 1 ≤ 1 + log (bracket ξ) :=
  le_add_of_nonneg_right (Real.log_nonneg (one_le_bracket ξ))
theorem logWeight_pos (ξ : Space d) : 0 < 1 + log (bracket ξ) :=
  zero_lt_one.trans_le (one_le_logWeight ξ)
theorem weight_pos (s r : ℝ) (ξ : Space d) : 0 < weight s r ξ :=
  mul_pos (Real.rpow_pos_of_pos (bracket_pos ξ) _)
    (Real.rpow_pos_of_pos (logWeight_pos ξ) _)

@[simp] theorem weight_basic (ξ : Space d) : weight 0 0 ξ = 1 := by simp [weight]
@[simp] theorem weight_noLog (s : ℝ) (ξ : Space d) : weight s 0 ξ = bracket ξ ^ s := by
  simp [weight]

theorem weight_add (b q s r : ℝ) (ξ : Space d) :
    weight (b+s) (q+r) ξ = weight b q ξ * weight s r ξ := by
  simp only [weight, Real.rpow_add (bracket_pos ξ), Real.rpow_add (logWeight_pos ξ)]
  ring

theorem weight_sub (b q s r : ℝ) (ξ : Space d) :
    weight (b-s) (q-r) ξ = weight b q ξ / weight s r ξ := by
  simp only [weight, Real.rpow_sub (bracket_pos ξ), Real.rpow_sub (logWeight_pos ξ)]
  ring

theorem weight_mono {b q s r : ℝ} (hb : b ≤ s) (hq : q ≤ r) (ξ : Space d) :
    weight b q ξ ≤ weight s r ξ :=
  mul_le_mul (rpow_le_rpow_of_exponent_le (one_le_bracket ξ) hb)
    (rpow_le_rpow_of_exponent_le (one_le_logWeight ξ) hq)
    (rpow_pos_of_pos (logWeight_pos ξ) _).le (rpow_pos_of_pos (bracket_pos ξ) _).le

theorem continuous_bracket : Continuous (bracket (d := d)) :=
  (continuous_const.add (continuous_norm.pow 2)).sqrt

theorem continuous_weight (s r : ℝ) : Continuous (weight (d := d) s r) :=
  (continuous_bracket.rpow_const (fun ξ => Or.inl (bracket_pos ξ).ne')).mul
    ((continuous_const.add (continuous_bracket.log fun ξ => (bracket_pos ξ).ne')).rpow_const
      fun ξ => Or.inl (logWeight_pos ξ).ne')

/-- Any strict positive power dominates every real logarithmic weight,
uniformly down to x=1. -/
theorem logWeight_le_power {s : ℝ} (hs : 0 < s) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (1 + log x) ^ r ≤ C * x ^ s := by
  by_cases hr : r ≤ 0
  · refine ⟨1,zero_lt_one,fun x hx => ?_⟩
    have hh := rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (log_nonneg hx) : 1 ≤ 1 + log x) hr
    rw [rpow_zero] at hh
    rw [one_mul]
    exact hh.trans (one_le_rpow hx hs.le)
  have hr' := lt_of_not_ge hr
  let a := s / r
  have ha : 0 < a := div_pos hs hr'
  refine ⟨(1 + 1/a) ^ r, by positivity, fun x hx => ?_⟩
  have hxp := zero_lt_one.trans_le hx
  have ht : 1 + log x ≤ (1 + 1/a) * x ^ a := by
    calc
      _ ≤ x ^ a + x ^ a / a := add_le_add (one_le_rpow hx ha.le) (log_le_rpow_div hxp.le ha)
      _ = _ := by ring
  have he : a * r = s := div_mul_cancel₀ _ hr'.ne'
  calc
    _ ≤ ((1 + 1/a) * x ^ a) ^ r :=
      Real.rpow_le_rpow (add_nonneg zero_le_one (log_nonneg hx)) ht hr'.le
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hxp.le, he]

theorem weight_dominated {b s : ℝ} (hb : b < s) (q r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : Space d, weight b q ξ ≤ C * weight s r ξ := by
  obtain ⟨C,hC,h⟩ := logWeight_le_power (sub_pos.mpr hb) (q-r)
  refine ⟨C,hC,fun ξ => ?_⟩
  have H := h _ (one_le_bracket ξ)
  rw [Real.rpow_sub (logWeight_pos ξ), Real.rpow_sub (bracket_pos ξ)] at H
  have h1 := (rpow_pos_of_pos (bracket_pos ξ) b)
  have h2 := (rpow_pos_of_pos (logWeight_pos ξ) r)
  unfold weight
  field_simp at H
  nlinarith

theorem weight_inverse_bound {s : ℝ} (hs : 0 < s) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : Space d, (weight s r ξ)⁻¹ ≤ C := by
  obtain ⟨C,hC,h⟩ := weight_dominated (d := d) hs 0 r
  refine ⟨C,hC,fun ξ => ?_⟩
  rw [← one_div, div_le_iff₀ (weight_pos s r ξ)]
  simpa using h ξ

end FLRW
