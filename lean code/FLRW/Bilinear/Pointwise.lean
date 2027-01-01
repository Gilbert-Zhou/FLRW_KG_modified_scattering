import FLRW.Bilinear.Ordered

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

lemma displacement (hd : LineData i u f g b) (hx : RegularPoint i f g b x) (z : ℝ) :
    ‖f (x+z • axis i)-f x‖ ≤ |z| * ‖g x‖ + 2*|z|^2*maxAlong i b x := by
  have ht := remainder_point hd hx.1 z
  rw [increment] at ht
  have h := norm_le_norm_sub_add (f (x+z • axis i)-f x) (z • g x)
  rw [norm_smul,Real.norm_eq_abs] at h
  linarith

lemma Bounds.forward (h : Bounds T e K) (hd : LineData i u f g b) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hx : RegularPoint i f g b x) (hy : RegularPoint i f g b (x+z • axis i))
    (ha : ‖f x‖ ≤ ‖f (x+z • axis i)‖) :
    ‖term T f g (x+z • axis i)-term T f g x‖ ≤
      16*K*(majorant e i f g b x z+majorant e i f g b (x+z • axis i) (-z)) := by
  have hl := hd.second.increment hd.cb hy.1 (-z)
  rw [neg_smul,add_neg_cancel_right,abs_neg,norm_sub_rev] at hl
  have he : majorant e i f g b (x+z • axis i) (-z) = majorant e i f g b (x+z • axis i) z := by
    simp only [majorant,budget,abs_neg]
  rw [he]
  exact h.ordered ha (hf _) hx.2 hy.2 (displacement hd hx z)
    (hd.second.increment hd.cb hx.1 z) hl

lemma Bounds.point (h : Bounds T e K) (hd : LineData i u f g b) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hx : RegularPoint i f g b x) (hy : RegularPoint i f g b (x+z • axis i)) :
    ‖term T f g (x+z • axis i)-term T f g x‖ ≤
      16*K*(majorant e i f g b x z+majorant e i f g b (x+z • axis i) (-z)) := by
  rcases le_total ‖f x‖ ‖f (x+z • axis i)‖ with h₁|h₁
  · exact h.forward hd hf hx hy h₁
  have he := h.forward hd hf hy (z:=-z)
    (by rwa [neg_smul,add_neg_cancel_right]) (by rwa [neg_smul,add_neg_cancel_right])
  rwa [neg_smul,add_neg_cancel_right,neg_neg,norm_sub_rev,add_comm (majorant _ _ _ _ _ _ _)] at he

end FLRW.Bilinear
