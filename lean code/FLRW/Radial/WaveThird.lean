import FLRW.Radial.Wave

/-! Third difference of the phase factor, estimated using first and second
differences of the exponential of the increment. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
variable {L A B C : ℝ} {r : ℂ → ℝ} {w h : ℂ}

lemma product_second (P Q : ℂ → ℂ) (w h : ℂ) :
    inc h (inc h (fun z => P z * Q z)) w =
      inc h (inc h P) w * Q (w+h+h) + 2 * inc h P w * inc h Q (w+h)
      + P w * inc h (inc h Q) w := by
  unfold inc
  ring

lemma wave_third (L : ℝ) (r : ℂ → ℝ) (h w : ℂ) :
    inc h (inc h (inc h (wave L r))) w =
      inc h (inc h (wave L r)) w * jump L r h (w+h+h) +
      2 * inc h (wave L r) w * inc h (wave L (inc h r)) (w+h) +
      wave L r w * inc h (inc h (wave L (inc h r))) w := by
  have h1 : inc h (wave L r) = fun x => wave L r x * jump L r h x := funext (inc_wave L r h)
  conv_lhs => rw [h1,product_second]
  rw [inc_jump]

def wCost (L A B C : ℝ) :=
  ((L*A)^2 + L*B) * (L*A) + 2 * (L*A) * (L*B) + ((L*B)^2 + L*C)

lemma third_bound (L : ℝ) (ht : Triple r w h A B C) :
    ‖inc h (inc h (inc h (wave L r))) w‖ ≤ wCost |L| A B C := by
  have ha := wave_bound L ht.a0
  have hb := second_bound L ht.a0 ht.a1 ht.b0
  have hc := second_bound L ht.b0 ht.b1 ht.c0
  have hA := (norm_nonneg _).trans ha
  have hB := (norm_nonneg _).trans hb
  rw [wave_third]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
    exact add_le_add (mul_le_mul hb (jump_bound L ht.a2) (norm_nonneg _) hB)
      (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
        (wave_bound L ht.b1) (norm_nonneg _) (by positivity))
  · rw [norm_mul,wave_norm,one_mul]
    exact hc

lemma product_id (P : ℂ → ℂ) (w h : ℂ) :
    inc h (inc h (inc h (fun z => z * P z))) w =
      w * inc h (inc h (inc h P)) w + 3*h * inc h (inc h P) (w+h) := by
  unfold inc
  ring

lemma product_bound (L : ℝ) (ht : Triple r w h A B C) (hw : ‖w‖ = 1) :
    ‖inc h (inc h (inc h (fun z => z * wave L r z))) w‖ ≤
      wCost |L| A B C + 3 * ‖h‖ * ((|L| * A)^2 + |L| * B) := by
  rw [product_id]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,hw,one_mul,Complex.norm_ofNat]
  exact add_le_add (third_bound L ht) (mul_le_mul_of_nonneg_left
    (second_bound L ht.a1 ht.a2 ht.b1) (by positivity))

end FLRW.Radial
