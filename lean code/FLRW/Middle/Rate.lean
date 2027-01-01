import FLRW.Middle.Energy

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

def variationCost (M : Model d) (U : LowConstants) (D C : ℝ) :=
  2*(C+M.corrCost U+2*M.corrCost U*M.forcingCost U D+2*(M.pfCost U*M.omegaHi))

lemma variationCost_pos (M : Model d) (U : LowConstants) (hd : 0 < D) (hc : 0 < C) :
    0 < M.variationCost U D C := by
  have := M.corrCost_pos U
  have := M.forcingCost_pos U hd
  have := M.omegaHi_pos
  have := M.pfCost_pos U
  unfold variationCost
  positivity

def middleApprox (M : Model d) (P : SquarePartition d) (s η c C δ : ℝ)
    (a : Amplitude d) (j : ℕ) (W : CField d) (y : ℝ) :=
  ‖M.movingSource P a j y - M.totalOp W y (M.movingBand P a j y)‖ ≤
   C*(δ^M.k*M.middleWeight j c y*‖zPath P a j y‖+M.bandTail s (3*η) δ j)

lemma LowBounds.rate_bound (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D) (ha : 2/M.σ ≤ A)
    (hc : c ≤ 1) (hC : 0 < C) (hj : 1 ≤ j)
    (hy : y ∈ Icc (M.firstTime j) (M.transition j)) (hX : ‖zPath P a j y‖ ≤ X)
    (herr : M.middleApprox P s η c C δ a j W y) :
    ‖M.bandRate P a j W y‖ ≤ M.variationCost U D C *
      (δ^M.k*X^2*M.middleWeight j c y+M.bandTail s (3*η) δ j*X) := by
  have h0 := (M.firstTime_nn j).trans hy.1
  have h1 := hy.2.trans (end_ge ha j)
  have hz := M.middleWeight_pos j c y
  have hp := rpow_nonneg h.nonneg M.k
  have hk := M.corrCost_pos U
  have hu := (M.movingBand_norm P a j y).le.trans hX
  have hv := h.broad_slope he hj ⟨h0,h1⟩ hX
  rw [← M.slide_isometry j y (M.zSlope P a j y)] at hv
  have ht := (h.boundary_op hy).trans (mul_le_of_le_one_right hk.le h.pow_unit)
  unfold middleApprox at herr
  have he' := herr.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hX (mul_nonneg hp hz.le)) le_rfl) hC.le)
  rw [Real.norm_eq_abs]
  exact change_bound hu hp hz.le (M.bandTail_nn _ _ h.nonneg j) hC.le hk.le
    (M.forcingCost_pos U he.cost).le (mul_pos (M.pfCost_pos U) M.omegaHi_pos).le he' hv
    (h.corr_rate hy.1 hc) (h.corr_norm hy.1 hc) ht (h.cross_norm j y c hu)

end FLRW.Model
