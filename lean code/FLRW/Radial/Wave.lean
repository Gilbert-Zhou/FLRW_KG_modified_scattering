import FLRW.Radial.Weighted

/-! Discrete chain rule for a complex exponential. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
variable {L A B C : ℝ} {r : ℂ → ℝ} {w h : ℂ}

def jump (L : ℝ) (r : ℂ → ℝ) (h w : ℂ) := wave L (inc h r) w - 1

lemma inc_wave (L : ℝ) (r : ℂ → ℝ) (h w : ℂ) :
    inc h (wave L r) w = wave L r w * jump L r h w := by
  simp only [inc,wave,jump,mul_sub,mul_one,← phasor_add]
  ring_nf

lemma jump_bound (L : ℝ) (ha : ‖inc h r w‖ ≤ A) : ‖jump L r h w‖ ≤ |L| * A := by
  have ht := phasor_lipschitz (L*inc h r w) 0
  rw [show phasor 0 = 1 by simp [phasor],sub_zero,abs_mul,← Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left ha (abs_nonneg _))

lemma wave_bound (L : ℝ) (ha : ‖inc h r w‖ ≤ A) :
    ‖inc h (wave L r) w‖ ≤ |L| * A :=
  (wave_diff L _ _ _).trans (mul_le_mul_of_nonneg_left ha (abs_nonneg _))

lemma inc_jump (L : ℝ) (r : ℂ → ℝ) (h : ℂ) :
    inc h (jump L r h) = inc h (wave L (inc h r)) := by
  ext1 x
  simp only [inc,jump,sub_sub_sub_cancel_right]

lemma wave_second (L : ℝ) (r : ℂ → ℝ) (h w : ℂ) :
    inc h (inc h (wave L r)) w =
      inc h (wave L r) w * jump L r h (w+h) + wave L r w * inc h (jump L r h) w := by
  change inc h (wave L r) (w+h) - inc h (wave L r) w = _
  conv_lhs => rw [inc_wave,inc_wave]
  change _ = _ + wave L r w * (jump L r h (w+h) - jump L r h w)
  unfold inc
  ring

lemma second_bound (L : ℝ) (ha : ‖inc h r w‖ ≤ A) (ha' : ‖inc h r (w+h)‖ ≤ A)
    (hb : ‖inc h (inc h r) w‖ ≤ B) :
    ‖inc h (inc h (wave L r)) w‖ ≤ (|L| * A)^2 + |L| * B := by
  rw [wave_second,inc_jump]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,wave_norm,one_mul,sq]
  exact add_le_add (mul_le_mul (wave_bound L ha) (jump_bound L ha') (norm_nonneg _)
    ((norm_nonneg _).trans (wave_bound L ha))) (wave_bound L hb)

end FLRW.Radial
