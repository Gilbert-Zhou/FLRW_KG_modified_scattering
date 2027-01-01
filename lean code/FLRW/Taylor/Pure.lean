import FLRW.Taylor.Cancellation

noncomputable section
open Real MeasureTheory Set Metric Filter Topology
namespace FLRW.Taylor
variable {F : ℂ → ℂ} {D : ℂ → Der} {γ K Y R : ℝ} {w a b c t : ℂ}

lemma Jet.stencil_bound (h : Jet γ K Y F D) (hw : ‖w‖ ≤ 1)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖stencil (F w) (F a) (F b) (F c)‖ ≤ 14*K := by
  have he (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖F v‖ ≤ K :=
    (h.size v hv).trans (mul_le_of_le_one_right h.pos.le hv)
  have ht (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖F v-F w‖ ≤ 2*K :=
    (norm_sub_le _ _).trans (by linarith [he w hw,he v hv])
  exact (combine_small (ht _ ha) (ht _ hb) (ht _ hc)).trans_eq (by ring)

lemma Jet.residual_single (h : Jet γ K Y F D) (hw : ‖w‖ ≤ 1)
    (ha : ‖a‖ ≤ R) (hr : R ≤ 1) :
    ‖residual F D w a‖ ≤ K*(Y*R)^(1+γ) := by
  have hR := (norm_nonneg _).trans ha
  have hp := h.scale_pos
  have hk := h.pos
  have he := h.residual_holder hw hr ha (b := 0) (by simpa)
  rw [show residual F D w 0 = 0 by simp [residual],sub_zero,sub_zero] at he
  refine he.trans ((mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ K*Y*(Y*R)^γ)).trans_eq ?_)
  rw [rpow_add_of_nonneg (mul_nonneg hp.le hR) zero_le_one h.gamma.le,rpow_one]
  ring

lemma Jet.osc_bound (h : Jet γ K Y F D) (hw : ‖w‖ ≤ 1)
    (ht : Y*(6*‖t‖) ≤ 1) :
    ‖osc F w t‖ ≤ 7*K*splitPow 3 (1+γ) ‖w‖ (Y*(6*‖t‖)) := by
  have hp := h.scale_pos
  have hk := h.pos
  have hr := le_mul_of_one_le_left (by positivity : 0 ≤ 6*‖t‖) h.scale
  have hR := hr.trans ht
  unfold splitPow
  split
  · next he =>
    have hn := hr.trans he
    by_cases hz : w = 0
    · rw [hz,norm_zero] at hn
      have he' : t = 0 := norm_eq_zero.mp (by linarith [norm_nonneg t])
      rw [he',show osc F w 0 = 0 by simp [osc,stencil]]
      rw [norm_zero]
      positivity
    refine (h.cubic w t (norm_pos_iff.mpr hz) hw hn).trans ?_
    rw [show 1+γ-3=γ-2 by ring,show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
    have he' : Y*‖t‖ ≤ Y*(6*‖t‖) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg t]) hp.le
    rw [← mul_assoc (7*K), mul_assoc 7]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num))
      (pow_le_pow_left₀ (by positivity) he' 3) (by positivity) (by positivity)
  rw [← combine_pure F D]
  have h1 : ‖t‖ ≤ 6*‖t‖ := by linarith [norm_nonneg t]
  have h2 : ‖(2:ℝ) • t‖ ≤ 6*‖t‖ := by rw [norm_smul,Real.norm_ofNat];linarith [norm_nonneg t]
  have h3 : ‖(3:ℝ) • t‖ ≤ 6*‖t‖ := by rw [norm_smul,Real.norm_ofNat];linarith [norm_nonneg t]
  rw [mul_assoc 7]
  exact combine_small (h.residual_single hw h1 hR) (h.residual_single hw h2 hR)
    (h.residual_single hw h3 hR)

end FLRW.Taylor
