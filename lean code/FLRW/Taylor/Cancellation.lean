import FLRW.Taylor.Jet

/-! Algebraic cancellation of the pure linear and bilinear Taylor contributions. -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
namespace FLRW.Taylor

def combine (a b c : ℂ) := c - 3*b + 3*a

lemma combine_sub (a b c a' b' c' : ℂ) :
    combine (a-a') (b-b') (c-c') = combine a b c - combine a' b' c' := by
  unfold combine
  ring

lemma combine_bound (a b c : ℂ) : ‖combine a b c‖ ≤ ‖c‖ + 3*‖b‖ + 3*‖a‖ := by
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · rw [norm_mul,Complex.norm_ofNat]
  rw [norm_mul,Complex.norm_ofNat]

lemma combine_small {a b c : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) :
    ‖combine a b c‖ ≤ 7*R := (combine_bound _ _ _).trans (by linarith)

lemma combine_map (L : Der) (a b c : ℂ) :
    combine (L a) (L b) (L c) = L (combine a b c) := by
  simp only [combine,show (3:ℂ) = ↑(3:ℝ) by norm_num,← Complex.real_smul,
    map_add,map_sub,map_smul]

lemma quadratic_cancel (B : ℂ →L[ℝ] Der) (h : ℂ) :
    combine (B h h) (B ((2:ℝ) • h) ((2:ℝ) • h))
      (B ((3:ℝ) • h) ((3:ℝ) • h)) = 0 := by
  simp only [combine,map_smul,smul_apply]
  simp only [Complex.real_smul,Complex.ofReal_ofNat]
  ring

lemma combine_residual (F : ℂ → ℂ) (D : ℂ → Der) (w a b c : ℂ) :
    combine (residual F D w a) (residual F D w b) (residual F D w c) =
      stencil (F w) (F (w+a)) (F (w+b)) (F (w+c)) - D w (combine a b c) := by
  rw [residual,residual,residual,combine_sub,combine_map]
  rfl

lemma combine_pure (F : ℂ → ℂ) (D : ℂ → Der) (w t : ℂ) :
    combine (residual F D w t) (residual F D w ((2:ℝ) • t))
      (residual F D w ((3:ℝ) • t)) = osc F w t := by
  have he : combine t ((2:ℝ) • t) ((3:ℝ) • t) = 0 := by
    simp only [combine,Complex.real_smul,Complex.ofReal_ofNat]; ring
  rw [combine_residual,he,map_zero,sub_zero]
  rfl

lemma stencil_split (F : ℂ → ℂ) (D : ℂ → Der) (w a b c t : ℂ) :
    stencil (F w) (F (w+a)) (F (w+b)) (F (w+c)) =
      D w (combine a b c) + osc F w t +
        combine (residual F D w a - residual F D w t)
          (residual F D w b - residual F D w ((2:ℝ) • t))
          (residual F D w c - residual F D w ((3:ℝ) • t)) := by
  rw [combine_sub,combine_pure,combine_residual]
  abel

end FLRW.Taylor
