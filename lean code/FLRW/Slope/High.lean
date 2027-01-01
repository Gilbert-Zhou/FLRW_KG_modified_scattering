import FLRW.Slope.Integration
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {d : ℕ} {i : Fin d} {g f b : Space d → ℂ} {u : CField d} {S M q β : ℝ}

def highCost (S q β : ℝ) := 2 * (2^q * capCost q β) * (gnOne S + maxCost S * gnTwo S)

lemma highCost_pos (hs : 2 ≤ S) (ht : S < 3) (hb : 0 < β) (hq : β < q) :
    0 < highCost S q β := by
  have hp : 1 < S := by linarith
  have := capCost_pos hb hq
  have := gnOne_pos hp ht
  have := gnTwo_pos hs ht
  have := maxCost_pos hp
  unfold highCost
  positivity

lemma high_total (h : LineDeriv i f g) (h' : LineDeriv i g b)
    (hf : Rep u f) (hM : ∀ y, ‖f y‖ ≤ M) (hm : 0 < M)
    (hg : Continuous g) (hg' : MemLp g 2 volume)
    (hbc : Continuous b) (hm' : MemLp b 2 volume)
    (hs : 2 ≤ S) (ht : S < 3) (hu : InH S 0 u)
    (hb : 0 < β) (hb' : β < 1) (he : q+β = 2*S) :
    totalVar i g q β ≤ ENNReal.ofReal (highCost S q β * M^(q-2) * dirEnergy S i u) := by
  have hp : 1 < S := by linarith
  have hq : β < q := by linarith
  have hc := capCost_pos hb hq
  have h1 := h.first_gn h' hf hM hg hg' hbc hm' hp ht hu
  have h2 := h.second_gn h' hf hM hg hg' hbc hm' hs ht hu
  obtain ⟨ha,hi,hj⟩ := maxAlong_strong i hbc.measurable hp h2.1
  have h3 := hj.trans (mul_le_mul_of_nonneg_left h2.2 (maxCost_pos hp).le)
  have hk : ∀ᵐ x ∂volume, (∫⁻ z, ENNReal.ofReal (chosen i g q β x z)) ≤ ENNReal.ofReal
      (2^q * capCost q β * (M^(-β) * ‖g x‖^(2*S) + M^(S-β) * (maxAlong i b x)^S)) :=
    ha.mono fun x hx => high_point h' hbc hx hm hb (by linarith) he
  refine (integrate_total hg.measurable (by positivity : 0 ≤ 2^q * capCost q β)
    (by positivity : 0 ≤ M^(-β)) (by positivity : 0 ≤ M^(S-β))
    (fun x => rpow_nonneg (norm_nonneg (g x)) (2*S))
    (fun x => rpow_nonneg (maxAlong_nonneg i b x) S) h1.1 hi h1.2 h3 hk).trans_eq ?_
  have h4 : M^(-β) * M^(2*S-2) = M^(q-2) := by
    rw [← rpow_add hm]; congr 1; linarith
  have h5 : M^(S-β) * M^(S-2) = M^(q-2) := by
    rw [← rpow_add hm]; congr 1; linarith
  unfold highCost
  congr 1
  linear_combination
    (2*(2^q * capCost q β)*gnOne S*dirEnergy S i u) * h4 +
    (2*(2^q * capCost q β)*maxCost S*gnTwo S*dirEnergy S i u) * h5

end FLRW.Slope
