import FLRW.Dyadic.Defect

noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW.Dyadic
open Smoothing
variable {d : ℕ} {a : ℝ}

lemma gauss_outer (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ ξ : Space d, freq j ≤ bracket ξ →
      (bracket ξ / freq j)^a * m j ξ ≤ C := by
  obtain ⟨C,hc,hC⟩ := poly_decay (show 0 ≤ a/2 by positivity)
    (by norm_num : (0:ℝ) < 1/2)
  refine ⟨C*exp (1/2),by positivity,?_⟩
  intro j ξ hx
  have hp := freq_pos j
  have h1 := (one_le_div hp).mpr hx
  have h2 := zero_lt_one.trans_le h1
  have hi := hC ((bracket ξ/freq j)^2) (one_le_pow₀ h1)
  rw [← rpow_two,← rpow_mul h2.le,show 2*(a/2) = a by ring,rpow_two] at hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (exp_pos (1/2)).le)
  rw [mul_assoc,← exp_add,m]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  have h3 : (freq j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (freq_one _)
  have h4 := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) h3 2
  rw [div_pow,bracket_sq,div_eq_mul_inv (1+‖ξ‖^2),← inv_pow]
  linarith

lemma damp_factor (ha : 0 ≤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ ξ : Space d,
      weight a 0 ξ * (1-residual j ξ) ≤ C * freq j ^ a * cut a j (bracket ξ) := by
  obtain ⟨C,hc,hC⟩ := gauss_outer (d := d) ha
  refine ⟨max 1 (2*C),le_max_left _ _,?_⟩
  intro j ξ
  have hp := freq_pos j
  have hb := bracket_pos ξ
  have h1 : 0 ≤ residual j ξ := sq_nonneg _
  rw [weight_noLog]
  rcases le_total (bracket ξ) (freq j) with h | h
  · have ht := rpow_le_one (div_nonneg hb.le hp.le) ((div_le_one hp).mpr h) ha
    rw [cut,min_eq_right ht,div_rpow hb.le hp.le,mul_assoc,mul_div_cancel₀ _ (rpow_pos_of_pos hp a).ne']
    exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ h1)).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · rw [cut_full ha h,mul_one]
    have he := hC j ξ h
    rw [div_rpow hb.le hp.le,div_mul_eq_mul_div,div_le_iff₀ (rpow_pos_of_pos hp a)] at he
    have h2 : 1-residual j ξ ≤ 2*m j ξ := by
      unfold residual
      nlinarith [sq_nonneg (m j ξ)]
    exact (mul_le_mul_of_nonneg_left h2 (rpow_nonneg hb.le _)).trans
      ((show bracket ξ^a * (2*m j ξ) ≤ 2*C * freq j^a by linarith).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end FLRW.Dyadic
