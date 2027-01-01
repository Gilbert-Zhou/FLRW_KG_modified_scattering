import FLRW.Slope.Data

/-! The first estimate of eq:slope. β = 2a and q = 2S - β. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW
open Slope
variable {d : ℕ} {i : Fin d} {g f b : Space d → ℂ} {u : CField d} {S M q β : ℝ}

def slopeWeight (S β : ℝ) (f g : Space d → ℂ) (x : Space d) :=
  ‖f x‖^(-β) * ‖g x‖^(2*S)

lemma slopeWeight_nn (S β : ℝ) (f g : Space d → ℂ) (x : Space d) :
    0 ≤ slopeWeight S β f g x := by unfold slopeWeight; positivity

lemma slopeWeight_meas (S β : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (slopeWeight S β f g) := by unfold slopeWeight; fun_prop

def slopeCost (S q β : ℝ) :=
  if β = 0 then gnOne S else baseCost q β * varCost S q β

lemma slopeCost_pos (hs : 1 < S) (ht : S < 3) (hb : 0 ≤ β) (hb' : β < 1) (hq : 2 < q) :
    0 < slopeCost S q β := by
  unfold slopeCost
  split
  · exact gnOne_pos hs ht
  · next h =>
    exact mul_pos (baseCost_pos q β) (varCost_pos hs ht (lt_of_le_of_ne hb (Ne.symm h))
      (by linarith : β < q))

lemma LineData.slope_positive (h : LineData i u f g b)
    (hM : ∀ y, ‖f y‖ ≤ M) (hm : 0 < M)
    (hs : 1 < S) (ht : S < 3) (hu : InH S 0 u)
    (hb : 0 ≤ β) (hb' : β < 1) (hq : 2 < q) (he : q+β = 2*S) :
    Mass (slopeWeight S β f g) (slopeCost S q β * M^(q-2) * hNorm S 0 u^2) := by
  rcases hb.eq_or_lt with e | hβ
  · subst β
    rw [add_zero] at he
    have hw : slopeWeight S 0 f g = fun x => ‖g x‖^(2*S) := by
      funext x
      simp [slopeWeight]
    rw [hw,he,slopeCost,ite_eq_left rfl]
    exact h.gn1 hM hs ht hu
  have hc := slopeCost_pos hs ht hb hb' hq
  apply Mass.of_extended (slopeWeight_meas _ _ h.rep.1.measurable h.cg.measurable)
    (slopeWeight_nn S β f g) (by positivity)
  have hd := direction i h.first h.rep.1 h.cg h.mass (by linarith : 1 ≤ q) hβ hb'
  simp only [density,he] at hd
  have ha := hd.trans (mul_le_mul_right (total h hM hm hs ht hu hβ hb' hq he) _)
  rw [← ENNReal.ofReal_mul (baseCost_pos q β).le,← mul_assoc,← mul_assoc] at ha
  rw [slopeCost,ite_eq_right hβ.ne']
  exact ha

theorem LineData.slope_tame (h : LineData i u f g b) (hM : ∀ y, ‖f y‖ ≤ M)
    (hs : 1 < S) (ht : S < 3) (hu : InH S 0 u)
    (hb : 0 ≤ β) (hb' : β < 1) (hq : 2 < q) (he : q+β = 2*S) :
    Mass (slopeWeight S β f g) (slopeCost S q β * M^(q-2) * hNorm S 0 u^2) := by
  have hm := (norm_nonneg _).trans (hM 0)
  have h1 := h.slope_positive (M := M+1) (fun y => (hM y).trans (by linarith))
    (by positivity) hs ht hu hb hb' hq he
  have hc : Continuous (fun t : ℝ => slopeCost S q β * t^(q-2) * hNorm S 0 u^2) :=
    (continuous_const.mul (continuous_id.rpow_const
      (fun _ => Or.inr (sub_pos.mpr hq).le))).mul continuous_const
  refine ⟨h1.1,ge_of_tendsto (hc.continuousWithinAt (s := Ioi M) (x := M)) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht'
  exact (h.slope_positive (fun y => (hM y).trans (mem_Ioi.mp ht').le) (hm.trans_lt ht')
    hs ht hu hb hb' hq he).2

end FLRW
