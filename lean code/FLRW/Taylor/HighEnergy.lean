import FLRW.Taylor.LowEnergy

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {S A B K Y γ : ℝ} {i : Fin d} {f g b : Space d → ℂ}
  {u : CField d} {F : ℂ → ℂ} {D : ℂ → Der}

def maxBound (S H : ℝ) := maxCost S * (gnTwo S * H^2)

def highExtra (S γ Y H B : ℝ) := splitCost S (2+γ) 0 * rateCost S Y B (maxBound S H)

lemma second_max (hd : LineData i u f g b) (hu : InH S 0 u) (hf : ∀ y, ‖f y‖ ≤ 1)
    (hs : 2 ≤ S) (ht : S < 3) :
    (∀ᵐ x ∂volume, dirMax i (fun w => ENNReal.ofReal ‖b w‖) x < ⊤) ∧
      Mass (fun x => (maxAlong i b x)^S) (maxBound S (hNorm S 0 u)) := by
  have hp : 1 < S := by linarith
  have hb := hd.gn2 hf hs ht hu
  rw [one_rpow,mul_one] at hb
  obtain ⟨ha,hi,hj⟩ := maxAlong_strong i hd.cb.measurable hp hb.1
  exact ⟨ha,hi,hj.trans (mul_le_mul_of_nonneg_left hb.2 (maxCost_pos hp).le)⟩

lemma Jet.high_energy (h : Jet γ K Y F D) (hd : LineData i u f g b) (hu : InH S 0 u)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hs : 2 ≤ S) (ht : S < 3) (hb : 1+γ < S) (hg : S < 2+γ)
    (ha : Mass (slopeWeight S (2*(S-(1+γ))) f g) A) (h1 : PowerBound (2*S) g B) :
    energy S (triple i (F ∘ f)) ≤ ENNReal.ofReal
      (jetCost S γ K Y (hNorm S 0 u) A (highExtra S γ Y (hNorm S 0 u) B)) := by
  have hp : 0 < S := by linarith
  obtain ⟨he,h2⟩ := second_max hd hu hf hs ht
  have hu' := first_parts hd hu hp ht hb h.scale_pos ha
  have hv := mixed_bound h.scale_pos.le hp hg hd.cg hd.cb h1 h2
  exact ((hu'.add hv).mul (14*K)).energy_le
    (he.mono fun x hx => h.high_point hd hf hx)

end FLRW.Taylor
