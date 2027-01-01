import FLRW.Dyadic.Filter

noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW.Dyadic
variable {d : ℕ} {a : ℝ}

lemma residual_four (j : ℕ) (ξ : Space d) :
    residual j ξ ≤ (bracket ξ / freq j)^4 := by
  have h0 : 0 ≤ 1 - m j ξ := sub_nonneg.mpr (m_one _ _)
  have he : 1 - m j ξ ≤ (bracket ξ / freq j)^2 := by
    rw [div_pow,bracket_sq,div_eq_mul_inv,← inv_pow]
    have h := add_one_le_exp (-((freq j)⁻¹^2 * ‖ξ‖^2)/2)
    unfold m
    linarith [sq_nonneg ((freq j)⁻¹),mul_nonneg (sq_nonneg ((freq j)⁻¹)) (sq_nonneg ‖ξ‖)]
  exact (pow_le_pow_left₀ h0 he 2).trans_eq (by ring)

lemma defect_le (ha : a ≤ 4) (ha0 : 0 ≤ a) (j : ℕ) (ξ : Space d) :
    residual j ξ ≤ cut a j (bracket ξ) := by
  have h1 := residual_one j ξ
  apply le_min h1
  have hp := div_pos (bracket_pos ξ) (freq_pos j)
  rcases le_total (bracket ξ/freq j) 1 with h | h
  · refine (residual_four _ _).trans ?_
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge hp h (by norm_num; exact ha)
  exact h1.trans (one_le_rpow h ha0)

lemma defect_norm (ha : a ≤ 4) (ha0 : 0 ≤ a) (j : ℕ) (u : CField d) :
    ‖u-lowPart j u‖ ≤ ‖damp a j u‖ := by
  rw [← FT.norm_map (u-lowPart j u)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [lowPart_residual j u,damp_norm_ae a j u] with ξ hx he
  rw [he,hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ residual j ξ from sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (defect_le ha ha0 j ξ) (norm_nonneg _)

end FLRW.Dyadic
