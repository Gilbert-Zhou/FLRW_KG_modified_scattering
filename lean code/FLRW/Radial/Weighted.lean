import FLRW.Radial.Holder

/-! Weighting the phasor difference by the rank-one coefficient
recovers the full Hölder exponent. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
variable {k γ L : ℝ}

def wave (L : ℝ) (r : ℂ → ℝ) (z : ℂ) := phasor (L * r z)
def amp (L : ℝ) := 1 + |L|
lemma amp_one (L : ℝ) : 1 ≤ amp L := le_add_of_nonneg_right (abs_nonneg _)
lemma amp_le (L : ℝ) : |L| ≤ amp L := le_add_of_nonneg_left zero_le_one
lemma amp_pos (L : ℝ) : 0 < amp L := zero_lt_one.trans_le (amp_one L)
@[simp] lemma wave_norm (L : ℝ) (r : ℂ → ℝ) (z : ℂ) : ‖wave L r z‖ = 1 := phasor_norm _

lemma wave_diff (L : ℝ) (r : ℂ → ℝ) (w v : ℂ) :
    ‖wave L r v - wave L r w‖ ≤ |L| * ‖r v-r w‖ :=
  (phasor_lipschitz _ _).trans_eq (by rw [← mul_sub,abs_mul,Real.norm_eq_abs])

lemma radius_weighted (hg : 0 < γ) (hg' : γ ≤ 1) (hk : γ ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w v : ℂ, ‖w‖ ≤ 1 → ‖v-w‖ ≤ 1 →
      ‖‖v‖^k - ‖w‖^k‖ * ‖w‖ ≤ C * ‖v-w‖ := by
  obtain ⟨C,hC,hl⟩ := (radius_hom k).annular (norm_pow_smooth k)
  obtain ⟨D,hD,hd⟩ := radius_holder hg hg' hk
  refine ⟨max C (2*D),hC.trans (le_max_left _ _),?_⟩
  intro w v hw h
  have hc := zero_lt_one.trans_le hC
  have hp := zero_lt_one.trans_le hD
  rcases le_or_gt ‖w‖ (2*‖v-w‖) with ht | ht
  · have hb := (hd w v hw h).trans (mul_le_of_le_one_right hp.le
      (rpow_le_one (norm_nonneg _) h hg.le))
    exact (mul_le_mul hb ht (norm_nonneg _) hp.le).trans ((le_of_eq
      (show D * (2*‖v-w‖) = 2*D*‖v-w‖ by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hw0 : 0 < ‖w‖ := by linarith [norm_nonneg (v-w)]
  refine (mul_le_mul_of_nonneg_right (hl w v hw0 (by linarith)) (norm_nonneg _)).trans ?_
  rw [mul_assoc,div_mul_cancel₀ _ hw0.ne']
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hc.le
    (rpow_le_one hw0.le hw (hg.le.trans hk))).trans (le_max_left _ _)) (norm_nonneg _)

lemma weighted_wave (hg : 0 < γ) (hg' : γ ≤ 1) (hk : γ ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, ∀ w v : ℂ, ‖w‖ ≤ 1 → ‖v-w‖ ≤ 1 →
      ‖phasor (L * ‖v‖^k) - phasor (L * ‖w‖^k)‖ * ‖w‖^k ≤ C * (amp L*‖v-w‖)^γ := by
  obtain ⟨C,hC,hl⟩ := radius_weighted hg hg' hk
  have hc := zero_lt_one.trans_le hC
  refine ⟨2*C^γ,by positivity,?_⟩
  intro L w v hw h
  have hp := amp_pos L
  refine (mul_le_mul (phasor_holder hg hg' _ _)
    (rpow_le_rpow_of_exponent_ge' (norm_nonneg w) hw hg.le hk)
    (by positivity) (by positivity)).trans ?_
  rw [← mul_sub,abs_mul,← Real.norm_eq_abs,mul_assoc,← mul_rpow (by positivity) (norm_nonneg _),
    mul_assoc (2:ℝ) (C^γ),← mul_rpow hc.le (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply rpow_le_rpow (by positivity) _ hg.le
  rw [mul_left_comm C]
  exact mul_le_mul (amp_le _) (hl w v hw h) (by positivity) hp.le

end FLRW.Radial
