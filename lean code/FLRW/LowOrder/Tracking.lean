import FLRW.LowOrder.Linear

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}


def trackingCost (M : Model d) (b C : ℝ) :=
  embeddingConst d b*C + embeddingConst d b*(√M.energyBound*C)

lemma trackingCost_nonneg (M : Model d) (b : ℝ) (hc : 0 ≤ C) : 0 ≤ M.trackingCost b C := by
  have h := embeddingConst_nonneg d b
  unfold trackingCost
  positivity

lemma track_perturb (hs : M.Regular b) (hy : 0 ≤ y) (hv : InH b 0 W)
    (h : HBound b 0 (u-W) (C*δ*exp (-c*y))) :
    Bounded (u-W) ∧ Bounded (M.disp y u-M.disp y W) ∧
    supNorm (u-W)+supNorm (M.disp y u-M.disp y W) ≤ M.trackingCost b C * δ * exp (-c*y) := by
  have hu := h.1.add hv
  rw [sub_add_cancel] at hu
  obtain ⟨h1,h2⟩ := h.sup hs.1
  obtain ⟨h3,h4⟩ := (M.disp_sub_bound (hs.half M) hy hu hv h).real_sup hs.1
  exact ⟨h1,h3,(add_le_add h2 h4).trans_eq (by unfold trackingCost; ring)⟩

lemma exp_cost_mono {r : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ δ) (hy : 0 ≤ y) (hr : r ≤ c) :
    C*δ*exp (-c*y) ≤ C*δ*exp (-r*y) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) hy))
    (by positivity)

def Tracked (M : Model d) (C c δ : ℝ) (a : Amplitude d) (W : CField d) : Prop :=
  ∀ y ≥ (0:ℝ), Bounded (a y-M.R y W) ∧ Bounded (M.disp y (a y)-M.C₀ (time y) (M.R y W)) ∧
    supNorm (a y-M.R y W) + supNorm (M.disp y (a y)-M.C₀ (time y) (M.R y W)) ≤
      C*δ*exp (-c*y)

namespace CriticalEstimates

theorem tracked (E : M.CriticalEstimates s b η) (ha : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {K δ : ℝ} {a : Amplitude d} {W : CField d},
      1 ≤ K → 0 ≤ δ → K*δ ≤ 1 → E.Ends K δ a W → M.LowPolynomial b A δ a W →
      M.Tracked C c δ a W := by
  obtain ⟨B,l,hb,hl,hB⟩ := disp_poly_free E.regular_b ha
  have hp := M.trackingCost_nonneg b E.end_pos.le
  refine ⟨M.trackingCost b E.endCost+B+1,min (M.margin s b) l,by positivity,
    lt_min E.rate.margin_pos hl,?_⟩
  intro K δ a W hk hd hu h hh y hy
  have hr := hh.rotated y hy
  obtain ⟨h1,h2,h3⟩ := track_perturb E.regular_b hy hr.1 (h.low_error hk hd hu hy)
  obtain ⟨h4,h5⟩ := hB hy hd hr
  obtain ⟨h6,h7⟩ := h2.add h4
  rw [sub_add_sub_cancel] at h6 h7
  refine ⟨h1,h6,?_⟩
  have h8 := h3.trans (exp_cost_mono hp hd hy (min_le_left _ l))
  have h9 := h5.trans (exp_cost_mono hb hd hy (min_le_right (M.margin s b) _))
  have ht : 0 ≤ δ*exp (-min (M.margin s b) l*y) := by positivity
  linarith only [h7,h8,h9,ht]

end CriticalEstimates
end FLRW.Model
