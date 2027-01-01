import FLRW.Band.Damping

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {D : ℝ}

def gainCost (M : Model d) (U : LowConstants) := |M.lam| * M.srcFactor *
  (M.p * U.peak^M.k) * M.obsFactor
def tailCost (M : Model d) (D : ℝ) := |M.lam| * M.srcFactor * D

lemma gainCost_pos (M : Model d) (U : LowConstants) : 0 < M.gainCost U := by
  have := M.srcFactor_pos
  have := M.obsFactor_pos
  have := M.p_pos
  have := U.peak_pos
  have := M.coupling
  unfold gainCost
  positivity

lemma tailCost_pos (M : Model d) (h : 0 < D) : 0 < M.tailCost D := by
  have := M.srcFactor_pos
  have := M.coupling
  unfold tailCost
  positivity

lemma LowBounds.force_norm (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j)) :
    ‖M.bandForce P a j y‖ ≤ M.p * U.peak^M.k * δ^M.k *
      ‖M.disp y (zPath P a j y)‖ + D * M.bandTail s (3*η) δ j := by
  have hp := h.peak.atTime hy.1
  have h1 := M.DN_bound hp.disp hp.disp_le (M.disp y (zPath P a j y))
  rw [mul_rpow U.peak_pos.le h.nonneg,← mul_assoc] at h1
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.force_diff he hj hy) h1)

lemma bandGain_le (M : Model d) (j : ℕ) (y : ℝ) : M.bandGain j y ≤ 1 := min_le_left _ _

lemma LowBounds.slope_le (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j)) :
    ‖M.zSlope P a j y‖ ≤ M.gainCost U * δ^M.k * M.bandGain j y * ‖zPath P a j y‖ +
      M.tailCost D * M.bandTail s (3*η) δ j := by
  have hs := (M.source_spec (time_nonneg hy.1) _).damped_force hy.1
    (M.bandForce_onBand P a hj y)
  have ht := h.force_norm he hj hy
  have := M.srcFactor_pos
  have := U.peak_pos
  have := M.p_pos
  have := h.nonneg
  have := he.cost
  have hB := M.bandTail_nn s (3*η) h.nonneg j
  rw [zSlope,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left (ht.trans
    (add_le_add (mul_le_mul_of_nonneg_left (h.z_observe P hj hy.1) (by positivity)) le_rfl)) (by positivity))) (abs_nonneg _)).trans ?_
  rw [mul_add,mul_add]
  apply add_le_add
  · unfold gainCost
    conv_rhs => rw [← Real.sq_sqrt (M.bandGain_pos j y).le]
    exact le_of_eq (by ring)
  · unfold tailCost
    have h1 := Real.sqrt_le_sqrt (M.bandGain_le j y)
    rw [sqrt_one] at h1
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) h1) (by positivity)) (abs_nonneg _)).trans_eq
        (by ring)

end FLRW.Model
