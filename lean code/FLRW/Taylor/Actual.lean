import FLRW.Taylor.Pure

/-! Separate the actual increments from the extrapolated values.
For a long step the extrapolations are not evaluated in the estimate. -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
namespace FLRW.Taylor
variable {F : ℂ → ℂ} {D : ℂ → Der} {γ K Y R E : ℝ} {w a b c t : ℂ}

def along (F : ℂ → ℂ) (w a b c : ℂ) :=
  stencil (F w) (F (w+a)) (F (w+b)) (F (w+c))

structure Samples (w a b c : ℂ) : Prop where
  base : ‖w‖ ≤ 1
  one : ‖w+a‖ ≤ 1
  two : ‖w+b‖ ≤ 1
  three : ‖w+c‖ ≤ 1

def changeErr (F : ℂ → ℂ) (D : ℂ → Der) (w a t : ℂ) :=
  residual F D w a - residual F D w t

def pureCost (γ Y : ℝ) (w t : ℂ) := splitPow 3 (1+γ) ‖w‖ (Y*(6*‖t‖))

lemma pureCost_nn (γ : ℝ) {Y : ℝ} (hy : 0 ≤ Y) (w t : ℂ) : 0 ≤ pureCost γ Y w t :=
  splitPow_nn _ _ (norm_nonneg _) (by positivity)

lemma Jet.short_bound (h : Jet γ K Y F D) (hs : Samples w a b c) (ht : Y*(6*‖t‖) ≤ 1)
    (h1 : ‖changeErr F D w a t‖ ≤ E)
    (h2 : ‖changeErr F D w b ((2:ℝ) • t)‖ ≤ E)
    (h3 : ‖changeErr F D w c ((3:ℝ) • t)‖ ≤ E) :
    ‖along F w a b c‖ ≤ K*Y*‖combine a b c‖ + 7*K*pureCost γ Y w t + 7*E := by
  rw [along,stencil_split F D _ _ _ _ t]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((D w).le_of_opNorm_le (h.bounded w (by linarith [hs.base])) _)
      (h.osc_bound hs.base ht))) (combine_small h1 h2 h3))

lemma Jet.long_bound (h : Jet γ K Y F D) (hs : Samples w a b c) (ht : 1 < Y*(6*‖t‖)) :
    ‖along F w a b c‖ ≤ 14*K*pureCost γ Y w t := by
  have hm := hs.base.trans_lt ht
  rw [pureCost,splitPow,ite_eq_right hm.not_ge]
  refine (h.stencil_bound hs.base hs.one hs.two hs.three).trans
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) h.pos.le) (one_le_rpow ht.le ?_))
  linarith [h.gamma]

def lowError (a b c t : ℂ) :=
  ‖a-t‖ + ‖b-(2:ℝ) • t‖ + ‖c-(3:ℝ) • t‖

lemma Jet.low_bound (h : Jet γ K Y F D) (hs : Samples w a b c) (t : ℂ) :
    ‖along F w a b c‖ ≤ 14*K*(Y*‖combine a b c‖ + pureCost γ Y w t + Y*lowError a b c t) := by
  have hp := h.scale_pos
  have hk := h.pos
  have hn := pureCost_nn γ hp.le w t
  have he : 0 ≤ lowError a b c t := by unfold lowError;positivity
  rcases le_or_gt (Y*(6*‖t‖)) 1 with ht | ht
  · have hr := (le_mul_of_one_le_left (by positivity : 0 ≤ 6*‖t‖) h.scale).trans ht
    have aux {v u : ℂ} (hv : ‖w+v‖ ≤ 1) (hu : ‖u‖ ≤ 1) (he' : ‖v-u‖ ≤ lowError a b c t) :
        ‖changeErr F D w v u‖ ≤ 2*K*Y*lowError a b c t :=
      (h.residual_lip hs.base (hv.trans (by norm_num))
        ((norm_add_le _ _).trans (by linarith [hs.base]))).trans
          (mul_le_mul_of_nonneg_left he' (by positivity))
    have h0 := norm_nonneg (a-t)
    have h1 := norm_nonneg (b-(2:ℝ) • t)
    have h2 := norm_nonneg (c-(3:ℝ) • t)
    refine (h.short_bound hs ht
      (aux hs.one (by linarith) (by unfold lowError; linarith))
      (aux hs.two (by rw [norm_smul,Real.norm_ofNat];linarith) (by unfold lowError;linarith))
      (aux hs.three (by rw [norm_smul,Real.norm_ofNat];linarith)
        (by unfold lowError;linarith))).trans ?_
    linarith [mul_nonneg hk.le hn,mul_nonneg (mul_pos hk hp).le (norm_nonneg (combine a b c))]
  exact (h.long_bound hs ht).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    (by positivity))

end FLRW.Taylor
