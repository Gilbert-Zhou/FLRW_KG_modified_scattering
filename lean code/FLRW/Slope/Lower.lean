import FLRW.Slope.Margin

/-! Second slope bound on the exact strict range, with the zero-weight endpoint. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW
open Slope
variable {d : ℕ} {i : Fin d} {g f b : Space d → ℂ} {u : CField d} {S s q β : ℝ}

def slopeLowerCost (d : ℕ) (s q β : ℝ) :=
  if β = 0 then (sobolevFactor d (s-1) q)^q else
  baseCost q β * ((2*sobolevFactor d (spaceOrder d s q β) q)^q * capCost (margin d s q β * q) β)

lemma slopeLowerCost_nn (hq : 2 < q) (hb : 0 ≤ β) (hb' : β < 1)
    (hl : 1+β/q+dimensionLoss d q < s) : 0 ≤ slopeLowerCost d s q β := by
  have ⟨_,_,hp,hs⟩ := margin_spec hq hb hb' hl
  have := baseCost_pos q β
  have := sobolevFactor_nonneg hs
  unfold slopeLowerCost
  split
  · next e =>
    have := sobolevFactor_nonneg (d := d) (s := s-1) (q := q) (by
      rw [e,zero_div] at hl; linarith)
    positivity
  · next e =>
    have := capCost_pos (lt_of_le_of_ne hb (Ne.symm e)) hp
    positivity

lemma LineData.first_bound_H (h : LineData i u f g b) (hu : InH s 0 u) (hs : 1 ≤ s) :
    ∃ v : CField d, Rep v g ∧ HBound (s-1) 0 v (hNorm s 0 u) := by
  have hw := gradient_spec (hu.mono hs le_rfl)
  have ht := hw.derivative_bound (s := s-1) (by rw [sub_add_cancel]; exact hu) i
  rw [sub_add_cancel] at ht
  exact ⟨_,h.first.gradient_rep h.rep h.cg h.mg hw,ht⟩

theorem LineData.slope_lower (h : LineData i u f g b) (hu : InH s 0 u)
    (hb : 0 ≤ β) (hb' : β < 1) (hq : 2 < q) (he : q+β = 2*S)
    (hl : 1+β/q+dimensionLoss d q < s) :
    Mass (slopeWeight S β f g) (slopeLowerCost d s q β * hNorm s 0 u^q) := by
  have hq' : 0 < q := by linarith
  have hs : 1 ≤ s := by linarith [dimensionLoss_nonneg d hq.le,div_nonneg hb hq'.le]
  obtain ⟨v,hv,hv'⟩ := h.first_bound_H hu hs
  have hn := hNorm_nonneg s 0 u
  rcases hb.eq_or_lt with e|hβ
  · subst β
    rw [zero_div] at hl
    rw [add_zero] at he
    have ht : dimensionLoss d q < s-1 := by linarith
    have hc := sobolevFactor_nonneg ht
    have hh := (hv'.1.sobolev hq.le ht).mono (mul_le_mul_of_nonneg_left hv'.2 hc)
    obtain ⟨hi,hj⟩ := hh.integral hq'
    have hw : slopeWeight S 0 f g =ᵐ[volume] fun x => ‖v x‖^q := by
      filter_upwards [hv.2] with x hx
      simp only [slopeWeight,neg_zero,rpow_zero,one_mul,hx,he]
    rw [slopeLowerCost,ite_eq_left rfl,← mul_rpow hc hn]
    exact ⟨hi.congr hw.symm,(integral_congr_ae hw).trans_le hj⟩
  have hc := slopeLowerCost_nn hq hb hb' hl
  apply Mass.of_extended (slopeWeight_meas _ _ h.rep.1.measurable h.cg.measurable)
    (slopeWeight_nn S β f g) (by positivity)
  obtain ⟨ht,ht',hp,hs'⟩ := margin_spec hq hb hb' hl
  have ht'' : HBound (spaceOrder d s q β + margin d s q β) 0 v (hNorm s 0 u) := by
    rwa [spaceOrder,sub_add_cancel]
  have h1 := direction i h.first h.rep.1 h.cg h.mass (by linarith : 1 ≤ q) hβ hb'
  simp only [density,he] at h1
  have h2 := h1.trans (mul_le_mul_right (lower_total i hv ht'' ht ht'.le hq.le hs' hβ hp) _)
  rw [← ENNReal.ofReal_mul (baseCost_pos q β).le,← mul_assoc] at h2
  rw [slopeLowerCost,ite_eq_right hβ.ne']
  exact h2

end FLRW
