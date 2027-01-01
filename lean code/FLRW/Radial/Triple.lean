import FLRW.Radial.Differences

/-! Three uniform estimates at all required nodes. -/
noncomputable section
open Real Set Metric Filter Topology
namespace FLRW.Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℂ → E} {w h : ℂ} {C : ℝ}

structure Triple (F : ℂ → E) (w h : ℂ) (A B C : ℝ) : Prop where
  a0 : ‖inc h F w‖ ≤ A
  a1 : ‖inc h F (w+h)‖ ≤ A
  a2 : ‖inc h F (w+h+h)‖ ≤ A
  b0 : ‖inc h (inc h F) w‖ ≤ B
  b1 : ‖inc h (inc h F) (w+h)‖ ≤ B
  c0 : ‖inc h (inc h (inc h F)) w‖ ≤ C

def ThirdBound (F : ℂ → E) (C : ℝ) :=
  ∀ w h : ℂ, ‖w‖ = 1 → 6 * ‖h‖ ≤ 1 →
    Triple F w h (C * ‖h‖) (C * ‖h‖^2) (C * ‖h‖^3)

lemma SmoothAway.first_inc (hf : SmoothAway F) (hw : ‖w‖ = 1)
    (hc : ∀ z ∈ annulus, ‖fderiv ℝ F z‖ ≤ C) (h : ℂ) :
    LimitOn (inc h F) w (1/2 - ‖h‖) (C*‖h‖) :=
  (hf.onBall hw).increment (fun x hx => hc x (annulus_mem hw hx)) h

lemma SmoothAway.third_bound (hf : SmoothAway F) :
    ∃ C : ℝ, 1 ≤ C ∧ ThirdBound F C := by
  obtain ⟨C1,h1,hC1⟩ := hf.next.bounded
  obtain ⟨C2,_,hC2⟩ := hf.next.next.bounded
  obtain ⟨C3,_,hC3⟩ := hf.next.next.next.bounded
  let K := max C1 (max C2 C3)
  have hk1 : C1 ≤ K := le_max_left _ _
  have hk2 : C2 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk3 : C3 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K,h1.trans hk1,?_⟩
  intro w h hw hh
  let D1 := fderiv ℝ F
  let D2 := fderiv ℝ D1
  have hg1 : LimitOn D1 w (1/2) K := fun x hx => (hC1 x (annulus_mem hw hx)).trans hk1
  have hg2 : LimitOn D2 w (1/2) K := fun x hx => (hC2 x (annulus_mem hw hx)).trans hk2
  have hg3 := hf.next.next.first_inc (C := K) hw (fun x hx => (hC3 x hx).trans hk3) h
  have h0 := hf.onBall hw
  have hD := hf.next.onBall hw
  have hA := h0.increment hg1 h
  have hB := (h0.shift h).increment (hD.increment hg2 h) h
  have hC := ((h0.shift h).shift h).increment
    ((hD.shift h).increment hg3 h) h
  rw [mul_assoc K,← sq] at hB
  rw [mul_assoc K,← sq,mul_assoc K,← pow_succ] at hC
  have hz : ‖w-w‖ = 0 := by simp
  have he : ‖w+h-w‖ = ‖h‖ := by simp
  have he' : ‖w+h+h-w‖ ≤ ‖h‖+‖h‖ := by simpa [add_assoc] using norm_add_le h h
  have hn := norm_nonneg h
  exact ⟨hA w (by linarith),hA _ (by linarith),hA _ (by linarith),
    hB w (by linarith),hB _ (by linarith),hC w (by linarith)⟩

end FLRW.Radial
