import FLRW.Band.Variation

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : ℝ → E} {b c : ℝ → ℝ} {x y a B C T : ℝ}

/-- An explicit primitive with a one-sided increment estimate. -/
def Accumulation (x y : ℝ) (b : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ H : ℝ → ℝ, (∀ t, HasDerivAt H (b t) t) ∧ H y - H x ≤ B

namespace Accumulation
lemma weaken (h : Accumulation x y b B) (hle : B ≤ C) : Accumulation x y b C := by
  obtain ⟨H,hd,hB⟩ := h
  exact ⟨H,hd,hB.trans hle⟩

lemma add (h : Accumulation x y b B) (k : Accumulation x y c C) :
    Accumulation x y (fun t => b t + c t) (B+C) := by
  obtain ⟨H,hd,hB⟩ := h
  obtain ⟨G,hg,hC⟩ := k
  exact ⟨fun t => H t + G t,fun t => (hd t).add (hg t),by dsimp; linarith⟩

lemma mul (h : Accumulation x y b B) (ha : 0 ≤ a) :
    Accumulation x y (fun t => a*b t) (a*B) := by
  obtain ⟨H,hd,hB⟩ := h
  exact ⟨fun t => a*H t,fun t => (hd t).const_mul a,by
    dsimp; rw [← mul_sub];exact mul_le_mul_of_nonneg_left hB ha⟩

lemma const (x y a : ℝ) : Accumulation x y (fun _ => a) (a*(y-x)) :=
  ⟨fun t => a*t, fun t => by simpa using (hasDerivAt_id' t).const_mul a,
    by dsimp; rw [mul_sub]⟩

lemma exponential (h : ∀ t, HasDerivAt b (a*b t) t) (ha : 0 < a)
    (hx : 0 ≤ b x) (hy : b y ≤ 1) : Accumulation x y b (1/a) := by
  refine ⟨fun t => b t/a,fun t => ?_,?_⟩
  · simpa only [mul_div_cancel_left₀ _ ha.ne'] using (h t).div_const a
  · dsimp;rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) ha.le

lemma decreasing (h : ∀ t, HasDerivAt b (-a*b t) t) (ha : 0 < a)
    (hx : b x ≤ 1) (hy : 0 ≤ b y) : Accumulation x y b (1/a) := by
  refine ⟨fun t => -b t/a,fun t => ?_,?_⟩
  · simpa only [Pi.neg_apply,neg_mul,neg_neg,mul_div_cancel_left₀ _ ha.ne'] using (h t).neg.div_const a
  · dsimp;rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) ha.le

lemma change (h : Accumulation x y b B) (hxy : x ≤ y)
    (hc : ContinuousOn f (Icc x y)) (hf : ∀ t ∈ Ioo x y, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Ioo x y, ‖g t‖ ≤ b t) : ‖f y - f x‖ ≤ B := by
  obtain ⟨H,hd,hB⟩ := h
  exact (variation_le hxy hc (fun t _ => (hd t).continuousAt.continuousWithinAt)
    hf (fun t _ => hd t) hg).trans hB

end Accumulation
end FLRW
