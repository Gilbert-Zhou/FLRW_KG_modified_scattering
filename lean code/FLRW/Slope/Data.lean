import FLRW.Slope.Low
import FLRW.Slope.High

/-! Smooth directional data for the composition proof. No bound on classical derivatives
is required beyond L² and continuity. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {i : Fin d} {g f b : Space d → ℂ} {u : CField d} {S M q β : ℝ}

structure LineData (i : Fin d) (u : CField d) (f g b : Space d → ℂ) : Prop where
  rep : Rep u f
  first : LineDeriv i f g
  second : LineDeriv i g b
  cg : Continuous g
  cb : Continuous b
  mg : MemLp g 2 volume
  mb : MemLp b 2 volume

def Mass {α : Type*} [MeasureSpace α] (F : α → ℝ) (C : ℝ) : Prop :=
  Integrable F ∧ (∫ x, F x) ≤ C

theorem Mass.of_extended {α : Type*} [MeasureSpace α] {F : α → ℝ} {C : ℝ}
    (hm : Measurable F) (hn : ∀ x, 0 ≤ F x) (hc : 0 ≤ C)
    (h : (∫⁻ x, ENNReal.ofReal (F x)) ≤ ENNReal.ofReal C) : Mass F C := by
  have ht : 0 ≤ᵐ[volume] F := .of_forall hn
  have hi : Integrable F :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal ht).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi ht] at h
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hc).mp h⟩

lemma LineData.mass (h : LineData i u f g b) : Integrable (fun x => ‖f x‖^2) :=
  (lp_sq_integrable u).congr (h.rep.2.symm.mono fun _ hx => by simp only [hx])

lemma LineData.gn1 (h : LineData i u f g b) (hM : ∀ y, ‖f y‖ ≤ M)
    (hs : 1 < S) (ht : S < 3) (hu : InH S 0 u) :
    PowerBound (2*S) g (gnOne S * M^(2*S-2) * hNorm S 0 u^2) := by
  have := (norm_nonneg _).trans (hM 0)
  have := gnOne_pos hs ht
  exact (h.first.first_gn h.second h.rep hM h.cg h.mg h.cb h.mb hs ht hu).isotropic
    (by positivity) (by linarith) hu

lemma LineData.gn2 (h : LineData i u f g b) (hM : ∀ y, ‖f y‖ ≤ M)
    (hs : 2 ≤ S) (ht : S < 3) (hu : InH S 0 u) :
    PowerBound S b (gnTwo S * M^(S-2) * hNorm S 0 u^2) := by
  have := (norm_nonneg _).trans (hM 0)
  have := gnTwo_pos hs ht
  exact (h.first.second_gn h.second h.rep hM h.cg h.mg h.cb h.mb hs ht hu).isotropic
    (by positivity) (by linarith) hu

namespace Slope

def varCost (S q β : ℝ) := if S < 2 then lowCost S q β else highCost S q β

lemma varCost_pos (hs : 1 < S) (ht : S < 3) (hb : 0 < β) (hq : β < q) :
    0 < varCost S q β := by
  unfold varCost
  split
  · next h => exact lowCost_pos hs h hb q
  · next h => exact highCost_pos (not_lt.mp h) ht hb hq

lemma total (h : LineData i u f g b) (hM : ∀ y, ‖f y‖ ≤ M) (hm : 0 < M)
    (hs : 1 < S) (ht : S < 3) (hu : InH S 0 u)
    (hb : 0 < β) (hb' : β < 1) (hq : 2 < q) (he : q+β = 2*S) :
    totalVar i g q β ≤ ENNReal.ofReal (varCost S q β * M^(q-2) * hNorm S 0 u^2) := by
  have := varCost_pos hs ht hb (by linarith : β < q)
  refine le_trans (b := ENNReal.ofReal (varCost S q β * M^(q-2) * dirEnergy S i u)) ?_
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hu.direction (by linarith) i).2 (by positivity)))
  unfold varCost
  split
  · next h' => exact low_total h.first h.rep hM hm h.cg h.mg hs h' hu hb hq he
  · next h' => exact high_total h.first h.second h.rep hM hm h.cg h.mg h.cb h.mb (not_lt.mp h') ht hu hb hb' he

end Slope
end FLRW
