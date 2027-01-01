import FLRW.Band.FirstDiff

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {D x : ℝ}

lemma LowBounds.first_energy (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (ha : 2/M.σ ≤ A) (hj : 1 ≤ j)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ M.firstTime j)
    (hX : ∀ t ∈ Icc x y, ‖zPath P a j t‖ ≤ X) :
    |‖zPath P a j y‖^2 - ‖zPath P a j x‖^2| ≤
      (2*M.gainCost U/M.α)*(δ^M.k*X^2) +
      (2*M.tailCost D)*(M.bandTail s (3*η) δ j * X)*(y-x) := by
  have hx' := hX x (left_mem_Icc.mpr hxy)
  have hy' := hX y (right_mem_Icc.mpr hxy)
  have h0 := h.first_diff he ha hj hx hxy hy hX
  have hh := (abs_norm_sub_norm_le _ _).trans h0
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine (mul_le_mul (by linarith : ‖zPath P a j y‖ + ‖zPath P a j x‖ ≤ 2*X)
    hh (abs_nonneg _) (by linarith [norm_nonneg (zPath P a j x)])).trans_eq ?_
  ring

lemma LowBounds.full_slope (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j)) :
    ‖M.zSlope P a j y‖ ≤ M.gainCost U * δ^M.k * ‖zPath P a j y‖ +
      M.tailCost D * M.bandTail s (3*η) δ j := by
  have := M.gainCost_pos U
  have := h.nonneg
  exact (h.slope_le he hj hy).trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (M.bandGain_le _ _)) (norm_nonneg _)) le_rfl)

end FLRW.Model
