import FLRW.Taylor.Actual

/-! A single dimensionless step length R controls the linear and quadratic parts.
This argument includes S = 2 and never integrates the first-order remainder at S = 2. -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
namespace FLRW.Taylor
variable {F : ℂ → ℂ} {D : ℂ → Der} {γ K Y R : ℝ} {w a b c t : ℂ}

lemma Jet.change_bound (h : Jet γ K Y F D) (hw : ‖w‖ ≤ 1)
    (hR : 0 ≤ R) (hr : R ≤ 1) (ht : Y*‖t‖ ≤ R/2)
    (ha : Y*‖a-t‖ ≤ R^2/2) :
    ‖changeErr F D w a t‖ ≤ K*R^(2+γ) := by
  have hp := h.scale_pos
  have hk := h.pos
  have hu : ‖a‖ ≤ R/Y := by
    rw [le_div_iff₀ hp,mul_comm]
    have he := mul_le_mul_of_nonneg_left
      (show ‖a‖ ≤ ‖a-t‖+‖t‖ by simpa using norm_add_le (a-t) t) hp.le
    nlinarith
  have hv : ‖t‖ ≤ R/Y := (le_div_iff₀ hp).mpr (by linarith)
  have hm := h.residual_holder hw (div_le_one_of_le₀ (hr.trans h.scale) hp.le) hu hv
  rw [mul_div_cancel₀ _ hp.ne'] at hm
  refine hm.trans ?_
  rw [rpow_add_of_nonneg hR (by norm_num) h.gamma.le,rpow_two]
  have hh : Y*‖a-t‖ ≤ R^2 := by linarith [sq_nonneg R]
  convert mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ K*R^γ) using 1 <;> ring

lemma Jet.high_bound (h : Jet γ K Y F D) (hs : Samples w a b c) (hR : 0 ≤ R)
    (ht : Y*(6*‖t‖) ≤ R) (ha : Y*‖a-t‖ ≤ R^2/2)
    (hb : Y*‖b-(2:ℝ) • t‖ ≤ R^2/2) (hc : Y*‖c-(3:ℝ) • t‖ ≤ R^2/2) :
    ‖along F w a b c‖ ≤ 14*K*(Y*‖combine a b c‖ + pureCost γ Y w t +
      splitPow (2+γ) 0 1 R) := by
  have hp := h.scale_pos
  have hk := h.pos
  have hn := pureCost_nn γ hp.le w t
  unfold splitPow
  split
  · next hr =>
    rw [one_rpow,one_mul]
    refine (h.short_bound hs (ht.trans hr)
      (h.change_bound hs.base hR hr (by linarith) ha)
      (h.change_bound hs.base hR hr (by rw [norm_smul,Real.norm_ofNat];linarith) hb)
      (h.change_bound hs.base hR hr (by rw [norm_smul,Real.norm_ofNat];linarith) hc)).trans ?_
    linarith [mul_nonneg hk.le hn,mul_nonneg (mul_pos hk hp).le (norm_nonneg (combine a b c)),
      mul_nonneg hk.le (rpow_nonneg hR (2+γ))]
  rw [rpow_zero]
  exact (h.stencil_bound hs.base hs.one hs.two hs.three).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))

end FLRW.Taylor
