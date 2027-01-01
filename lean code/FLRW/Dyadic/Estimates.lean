import FLRW.Dyadic.Outer
import FLRW.Interpolation

noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW.Dyadic
open Smoothing
variable {d : ℕ} {a : ℝ} {u : CField d}

lemma lowPart_high (d : ℕ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (j : ℕ) (u : CField d),
      HBound a 0 (lowPart j u) (C * freq j^a * ‖damp a j u‖) := by
  obtain ⟨C,hc,hC⟩ := damp_factor (d := d) ha
  refine ⟨C,hc,?_⟩
  intro j u
  have hp := inv_pos.mpr (freq_pos j)
  have hi : InH a 0 (lowPart j u) := (heat_high hp ha u).add (heat_high hp ha _)
  refine ⟨hi,?_⟩
  rw [← norm_coord hi]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coord_ae hi,lowPart_ft j u,damp_norm_ae a j u] with ξ hx he h'
  rw [hx,norm_weighted,he,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (residual_one j ξ)),h',← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC j ξ) (norm_nonneg _)

lemma damp_high (hu : InH a 0 u) (j : ℕ) : freq j^a * ‖damp a j u‖ ≤ hNorm a 0 u := by
  have hp := rpow_pos_of_pos (freq_pos j) a
  rw [← norm_coord hu,← Real.norm_of_nonneg hp.le,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coord_ae hu,damp_norm_ae a j u,Lp.coeFn_smul (freq j^a) (damp a j u)]
    with ξ hx he h'
  rw [hx,h',Pi.smul_apply,norm_smul,Real.norm_of_nonneg hp.le,he,norm_weighted,weight_noLog,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hb := bracket_pos ξ
  refine (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) ((bracket ξ/freq j)^a)) hp.le).trans_eq ?_
  rw [div_rpow hb.le (freq_pos j).le,mul_div_cancel₀ _ hp.ne']

lemma damp_split (a : ℝ) (j : ℕ) (v w : CField d) :
    ‖damp a j v‖ ≤ ‖v-w‖ + ‖damp a j w‖ := by
  have h := norm_le_norm_sub_add (damp a j v) (damp a j w)
  rw [← damp_sub] at h
  exact h.trans (add_le_add (damp_norm _ _ _) le_rfl)

end FLRW.Dyadic
