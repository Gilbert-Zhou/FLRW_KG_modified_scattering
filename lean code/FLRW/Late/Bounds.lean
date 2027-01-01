import FLRW.Late.Corrected

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open FLRW.Taylor FLRW.Periodic
open Complex (I)
variable {z : ℂ} {v : CField d}

def lateCost (M : Model d) (U : LowConstants) (D C : ℝ) :=
  2*M.matchCost U D C + M.rfCost U + M.pfCost U*M.forcingCost U D +
    (M.bandMeanConst * U.radius^M.k)*M.pfCost U

lemma lateCost_pos (M : Model d) (U : LowConstants) (hd : 0 < D) (hc : 0 < C) :
    0 < M.lateCost U D C := by
  have := M.matchCost_pos U hd hc
  have := M.rfCost_pos U
  have := M.pfCost_pos U
  have := M.forcingCost_pos U hd
  have := M.bandMeanConst_pos
  have := U.radius_pos
  unfold lateCost
  positivity

lemma LowBounds.transfer_late (h : M.LowBounds b U δ a W) (ht : M.transition j ≤ t) :
    ‖M.transferOp (M.transition j) W t‖ ≤ M.transferCost U*(1+(t-M.transition j)) := by
  have hh := h.transfer_norm (M.transition j) t
  rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)] at hh

lemma LowBounds.late_residual (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (hj : 1 ≤ j)
    (ht : t ∈ Icc (M.transition j) (bandEnd A j)) (hX : ‖M.compensated P a j W t‖ ≤ X) :
    ‖M.lateResidual P a j W t‖ ≤ M.lateCost U D C *
      ((M.transferCost U*(1+(t-M.transition j)))^2*M.coeffDecay U δ j t*X +
        M.transferCost U*(1+(t-M.transition j))*M.bandTail s (3*η) δ j) := by
  have h0 := h.nonneg
  have hZ := h.transfer_recover (v:=zPath P a j t) ht.1 hX
  have hQ := h.transfer_late ht.1
  have hK := (M.matchCost_pos U he.cost hc.pos).le
  have hb : 0 ≤ M.coeffDecay U δ j t := by unfold coeffDecay; positivity
  refine Late.estimate hb ((norm_nonneg _).trans (h.mean_norm t))
    (M.pfCost_pos U).le (M.rfCost_pos U).le (M.forcingCost_pos U he.cost).le
    hK (h.coeffDecay_le ht.1) ((norm_nonneg _).trans hQ) ((norm_nonneg _).trans hX)
    (M.bandTail_nn _ _ h.nonneg _) hQ (h.mean_norm t) (h.late_pf ht.1) (h.late_rf ht.1)
    hZ (h.broad_slope he hj ⟨(M.transition_nn j).trans ht.1,ht.2⟩ hZ) ?_
  refine (h.match_late he hc hj ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul ?_ hZ (norm_nonneg _) (by positivity)) _) hK)
  rw [coeffDecay,← mul_assoc,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lateWeight_le U ht.1) (by positivity)

lemma LowBounds.late_boundary (h : M.LowBounds b U δ a W) (ht : M.transition j ≤ t)
    (hX : ‖M.compensated P a j W t‖ ≤ X) :
    ‖M.compensated P a j W t-M.lateModified P a j W t‖ ≤ M.pfCost U*
      ((M.transferCost U*(1+(t-M.transition j)))^2*M.coeffDecay U δ j t*X) := by
  have h0 := h.nonneg
  have hQ := h.transfer_late ht
  exact Late.boundary (by unfold coeffDecay; positivity) (M.pfCost_pos U).le
    ((norm_nonneg _).trans hQ) hQ (h.late_pf ht) (h.transfer_recover ht hX)

end FLRW.Model
