import FLRW.Middle.Corrections

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Sylvester
open Complex (I)
open Middle

def bandEnergy (M : Model d) (P : SquarePartition d) (a : Amplitude d) (j : ℕ)
    (W : CField d) (y : ℝ) :=
  modified (M.fastPrimitive W y) (M.meanPrimitive j W y) (M.movingBand P a j y)

def bandRate (M : Model d) (P : SquarePartition d) (a : Amplitude d) (j : ℕ)
    (W : CField d) (y : ℝ) :=
  changeRate (M.fastPrimitive W y) (M.meanPrimitive j W y)
    (M.fastResidual W y + M.meanPrimitiveRate j W y) (M.movingBand P a j y)
    (M.movingSource P a j y) (M.gyro j y (M.movingBand P a j y))
    (M.movingSource P a j y - M.totalOp W y (M.movingBand P a j y))

lemma LowBounds.energy_deriv (h : M.LowBounds b U δ a W)
    (P : SquarePartition d) (hj : 1 ≤ j) (hy : M.firstTime j ≤ y) :
    HasDerivAt (M.bandEnergy P a j W) (M.bandRate P a j W y) y := by
  have hu := h.limit_peak.1
  exact modified_deriv (g:=M.gyro j y (M.movingBand P a j y)) (H:=M.meanOp W y)
    (h.moving_deriv P j ((M.firstTime_pos hj).trans_le hy))
    (M.fastPrimitive_deriv hu y) (meanPrimitive_deriv hy hu)
    (M.gyro_skew j y _) (mean_cancel hy hu _)

lemma LowBounds.energy_endpoint (h : M.LowBounds b U δ a W)
    (hy : y ∈ Icc (M.firstTime j) (M.transition j)) (hX : ‖zPath P a j y‖ ≤ X) :
    |‖zPath P a j y‖^2-M.bandEnergy P a j W y| ≤ 2*M.corrCost U*(δ^M.k*X^2) := by
  rw [← M.movingBand_norm]
  exact endpoint ((M.movingBand_norm P a j y).le.trans hX) (h.boundary_op hy)

def forcingCost (M : Model d) (U : LowConstants) (D : ℝ) :=
  M.gainCost U + M.tailCost D

lemma forcingCost_pos (M : Model d) (U : LowConstants) (hd : 0 < D) :
    0 < M.forcingCost U D := add_pos (M.gainCost_pos U) (M.tailCost_pos hd)

lemma LowBounds.broad_slope (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j)) (hX : ‖zPath P a j y‖ ≤ X) :
    ‖M.zSlope P a j y‖ ≤ M.forcingCost U D*(X+M.bandTail s (3*η) δ j) := by
  have hp := M.gainCost_pos U
  have hq := M.tailCost_pos he.cost
  have ht := M.bandTail_nn s (3*η) h.nonneg j
  have hx := (norm_nonneg _).trans hX
  refine (h.full_slope he hj hy).trans ?_
  rw [forcingCost,mul_add]
  exact add_le_add (mul_le_mul ((mul_le_of_le_one_right hp.le h.pow_unit).trans
    (le_add_of_nonneg_right hq.le)) hX (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le) ht)

end FLRW.Model
