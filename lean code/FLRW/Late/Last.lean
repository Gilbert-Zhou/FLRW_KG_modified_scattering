import FLRW.Late.Absorption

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

/-- The linearized terminal coordinate. -/
def Y (M : Model d) (P : SquarePartition d) (W : CField d) (j : ℕ) :=
  M.phaseOp (M.transition j) W (P.project j W)

lemma LowBounds.terminal_rotation (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D) (ha : 2/M.σ ≤ A)
    (hj : 1 ≤ j) (ht : t ∈ Icc 0 (bandEnd A j)) :
    ‖P.project j (M.R t W)-M.phaseOp t W (P.project j W)‖ ≤
      D * M.bandTail s (3*η) δ j := by
  have hb := (M.transition_nn j).trans (end_ge ha j)
  have h0 := U.poly_pos
  have h1 := h.nonneg
  refine he.rot hj h.nonneg h.unit (h.poly.terminal.mono ?_) (by rw [abs_of_nonneg ht.1];exact ht.2)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))

lemma LowBounds.B_Y (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D) (ha : 2/M.σ ≤ A)
    (hj : 1 ≤ j) :
    ‖M.B P W j-M.Y P W j‖ ≤ D * M.bandTail s (3*η) δ j :=
  h.terminal_rotation he ha hj ⟨M.transition_nn j,end_ge ha j⟩

lemma end_exp (h : s+3*η ≤ U.decay*A) (j : ℕ) :
    exp (-U.decay*bandEnd A j) ≤ freq j^(-(s+3*η)) := by
  rw [Real.rpow_def_of_pos (freq_pos j),bandEnd,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right h (logFreq_nn j)]

lemma LowBounds.at_end (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D) (ha : 2/M.σ ≤ A)
    (hd : s+3*η ≤ U.decay*A) (hj : 1 ≤ j) :
    ‖zPath P a j (bandEnd A j)-M.phaseOp (bandEnd A j) W (P.project j W)‖ ≤
      (U.err+D) * M.bandTail s (3*η) δ j := by
  have ht := (M.transition_nn j).trans (end_ge ha j)
  have := h.nonneg
  have := U.err_pos
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.project j (M.R (bandEnd A j) W)) _).trans
    (add_le_add ?_ (h.terminal_rotation he ha hj ⟨ht,le_rfl⟩))
  rw [zPath,← P.project_sub,bandTail,← mul_assoc]
  exact (P.project_norm_le _ _).trans ((h.error _ ht).trans
    (mul_le_mul_of_nonneg_left (end_exp hd j) (by positivity)))

lemma LowBounds.last_Y (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D) (ha : 2/M.σ ≤ A)
    (hd : s+3*η ≤ U.decay*A) (hj : 1 ≤ j) :
    ‖M.compensated P a j W (bandEnd A j)-M.Y P W j‖ ≤
      M.transferCost U*(U.err+D)*M.earlierTail s η δ A j := by
  have hQ := h.transfer_late (end_ge ha j)
  have hQ' := hQ.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sub_le_self _ (M.transition_nn j))) (M.transferCost_pos U).le)
  have hx := (M.transferOp (M.transition j) W (bandEnd A j)).le_of_opNorm_le hQ'
    (zPath P a j (bandEnd A j)-M.phaseOp (bandEnd A j) W (P.project j W))
  rw [map_sub,← ContinuousLinearMap.mul_apply,M.transfer_phase h.limit_peak.1] at hx
  exact (hx.trans (mul_le_mul_of_nonneg_left (h.at_end he ha hd hj)
    ((norm_nonneg _).trans hQ'))).trans_eq (by unfold earlierTail; ring)

end FLRW.Model
