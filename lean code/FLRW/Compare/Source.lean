import FLRW.Compare.Shift

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}

lemma positive_combo {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : a*x+b*y ≤ (a+b)*(x+y) := by
  linarith [mul_nonneg ha hy,mul_nonneg hb hx]

lemma scaled_combo {p q x z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hd : 0 ≤ D) (hb : 0 ≤ B) (h3 : B ≤ 3) :
    B*(q*p*x+D*z) ≤ (q+3*D)*(p*B*x+z) := by
  refine le_trans ?_ (positive_combo hq (mul_nonneg (by norm_num) hd) (by positivity) hz)
  linarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg hd hz)]

def matchCost (M : Model d) (U : LowConstants) (D C : ℝ) :=
  |M.lam| * ((√2*2*M.forceBandCost)*(M.bandInput U*M.obsFactor+3*D) +
    M.m⁻¹*(D+M.bandLinCost U C))

lemma matchCost_pos (M : Model d) (U : LowConstants) (hd : 0 < D) (hc : 0 < C) :
    0 < M.matchCost U D C := by
  have := M.mass
  have := M.coupling
  have := M.forceBandCost_pos
  have := M.bandInput_pos U
  have := M.obsFactor_pos
  have := M.bandLinCost_pos U hc
  unfold matchCost
  positivity

/-- Approximate the *actual* band-limited force before replacing its
argument by DN. No Fourier support assertion about the DN product is needed. -/
theorem LowBounds.match_source (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j))
    (hO : M.WindowControl j y B O θ) (ht : exp (-M.coeffRate U*y) ≤ B) (h3 : B ≤ 3) :
    ‖O (M.zSlope P a j y) - M.totalOp W y (O (zPath P a j y))‖ ≤
      M.matchCost U D C*(δ^M.k*B*‖zPath P a j y‖+M.bandTail s (3*η) δ j) := by
  have ha := M.bandInput_pos U
  have hb := M.obsFactor_pos
  have hn := M.forceBandCost_pos
  have hm := M.mass
  have hw := hO.nonneg
  have hd := h.nonneg
  have hz := M.bandTail_nn s (3*η) hd j
  have hk := M.bandLinCost_pos U hc.pos
  have hi := hO.inject (M.bandForce_onBand P a hj y)
  rw [mul_assoc (√2*2*M.forceBandCost)] at hi
  have hh := hi.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (h.band_input he hj hy) hw).trans (scaled_combo (rpow_nonneg hd _)
      (mul_pos ha hb).le (norm_nonneg _) hz he.cost.le hw h3)) (by positivity))
  have h2 := h.input_comparison he hc hj hy hO ht
  rw [add_comm] at h2
  have H := h2.trans (positive_combo hk.le he.cost.le (by positivity) hz)
  rw [zSlope,map_smul,M.totalOp_eq h.limit_peak.1,← smul_sub,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (M.G₀ (time y) (M.bandForce P a j y)) _) (abs_nonneg _)).trans ?_
  rw [free_force_diff]
  refine (mul_le_mul_of_nonneg_left (add_le_add hh
    (mul_le_mul_of_nonneg_left H (inv_pos.mpr hm).le)) (abs_nonneg _)).trans_eq ?_
  unfold matchCost
  ring

end FLRW.Model
