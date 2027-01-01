import FLRW.Compare.Source

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}

lemma LowBounds.match_middle (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (ha : 2/M.σ ≤ A) (hj : 1 ≤ j)
    (hy : y ∈ Icc (M.firstTime j) (M.transition j)) :
    M.middleApprox P s η (M.coeffRate U) (M.matchCost U D C) δ a j W y := by
  have hy0 := (M.firstTime_nn j).trans hy.1
  have h1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (M.coeffRate_pos U).le) hy0)
  have h2 := M.speedScale_le hy.1
  have h3 := inv_le_one_of_one_le₀ (M.oscScale_ge hy.2)
  refine h.match_source he hc hj ⟨hy0,hy.2.trans (end_ge ha j)⟩
    (M.middle_window j hy0 (M.coeffRate_le U)) ?_ ?_
  · exact (le_add_of_nonneg_right (M.speedScale_pos j y).le).trans
      (le_add_of_nonneg_right (inv_pos.mpr (M.oscScale_pos j y)).le)
  · unfold middleWeight
    linarith

lemma LowBounds.match_late (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (hj : 1 ≤ j)
    (hy : y ∈ Icc (M.transition j) (bandEnd A j)) :
    ‖M.zSlope P a j y-M.totalOp W y (zPath P a j y)‖ ≤
      M.matchCost U D C*(δ^M.k*M.lateWeight j (M.coeffRate U) y*‖zPath P a j y‖+
        M.bandTail s (3*η) δ j) := by
  have hy0 := (M.transition_nn j).trans hy.1
  have h1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (M.coeffRate_pos U).le) hy0)
  have h2 : M.oscScale j y ≤ 1 := by
    rw [← M.oscScale_end j]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hy.1 (neg_nonpos.mpr M.σ_pos.le))) (sq_nonneg _)
  have ht : M.lateWeight j (M.coeffRate U) y ≤ 3 := by
    unfold lateWeight
    linarith
  have hh := h.match_source he hc hj ⟨hy0,hy.2⟩ (M.late_window j hy0 (M.coeffRate_le U))
    (le_add_of_nonneg_right (M.oscScale_pos j y).le) ht
  simp only [ContinuousLinearMap.one_apply] at hh
  exact hh

def secondV (M : Model d) (U : LowConstants) (D C : ℝ) :=
  M.variationCost U D (M.matchCost U D C)
def secondCost (M : Model d) (U : LowConstants) (D C : ℝ) :=
  4*M.corrCost U+M.secondV U D C*M.middleIntegral (M.coeffRate U)

lemma secondV_pos (M : Model d) (U : LowConstants) (hd : 0 < D) (hc : 0 < C) :
    0 < M.secondV U D C := M.variationCost_pos U hd (M.matchCost_pos U hd hc)

lemma secondCost_pos (M : Model d) (U : LowConstants) (hd : 0 < D) (hc : 0 < C) :
    0 < M.secondCost U D C :=
  add_pos (mul_pos (by norm_num) (M.corrCost_pos U)) (mul_pos
    (M.secondV_pos U hd hc) (M.middleIntegral_pos (M.coeffRate_pos U)))

theorem LowBounds.second_energy (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (ha : 2/M.σ ≤ A) (hj : 1 ≤ j)
    (hx : M.firstTime j ≤ x) (hxy : x ≤ y) (hy : y ≤ M.transition j)
    (hX : ∀ t ∈ Icc x y, ‖zPath P a j t‖ ≤ X) :
    |‖zPath P a j y‖^2 - ‖zPath P a j x‖^2| ≤
      M.secondCost U D C*(δ^M.k*X^2)+M.secondV U D C*(M.bandTail s (3*η) δ j*X)*(y-x) :=
  h.middle_energy he ha (M.coeffRate_pos U) (M.coeffRate_le U)
    (M.matchCost_pos U he.cost hc.pos) hj hx hxy hy hX
    (fun _ ht => h.match_middle he hc ha hj ⟨hx.trans ht.1,ht.2.trans hy⟩)

end FLRW.Model
