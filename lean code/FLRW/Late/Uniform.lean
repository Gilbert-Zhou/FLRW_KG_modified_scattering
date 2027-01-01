import FLRW.Late.Parameters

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
namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

lemma early_error (hd : 0 ≤ δ) (j : ℕ) :
    M.earlierError U q.D q.C*M.earlierTail s η δ q.A j ≤ q.ee * M.bandTail s η δ j := by
  rw [ee,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((M.earlier_le_later s η hd q.scale j).trans (q.tail hd j))
    (M.earlierError_pos U q.lin.cost q.coeff.pos).le

lemma late_error (hd : 0 ≤ δ) (j : ℕ) :
    M.laterError U q.D q.C*M.laterTail s η δ q.A j ≤ q.leCost * M.bandTail s η δ j := by
  rw [leCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.tail hd j) (M.laterError_pos U q.lin.cost q.coeff.pos).le

lemma terminal_error (h : M.LowBounds b U δ a W) (hj : 1 ≤ j) :
    ‖M.compensated P a j W (bandEnd q.A j)-M.Y P W j‖ + ‖M.B P W j-M.Y P W j‖ ≤
      q.te * M.bandTail s η δ j := by
  have ht := M.earlier_le_later s η h.nonneg q.scale j
  have he : M.bandTail s (3*η) δ j ≤ M.earlierTail s η δ q.A j :=
    le_mul_of_one_le_right (M.bandTail_nn _ _ h.nonneg _)
      (le_add_of_nonneg_right ((M.transition_nn j).trans (end_ge q.scale j)))
  have hd := q.lin.cost
  have := M.transferCost_pos U
  have := U.err_pos
  refine (add_le_add (h.last_Y q.lin q.scale q.damp hj) (h.B_Y q.lin q.scale hj)).trans ?_
  rw [te,mul_assoc (_+_),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (ht.trans (q.tail h.nonneg j)) (by positivity))
    (mul_le_mul_of_nonneg_left (he.trans (ht.trans (q.tail h.nonneg j))) hd.le)

theorem early (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j)
    (hy : y ∈ Icc 0 (M.transition j)) :
    ‖zPath P a j y‖ ≤ 2*‖zPath P a j 0‖ + 2*(q.ee*M.bandTail s η δ j) ∧
      |‖zPath P a j y‖ - ‖zPath P a j 0‖| ≤
        2*(q.ec*δ^M.k)*‖zPath P a j 0‖+2*(q.ee*M.bandTail s η δ j) := by
  obtain ⟨h1,h2⟩ := h.early_compare q.lin q.coeff q.scale hj (q.small h.nonneg hs).2.1 hy
  have he := mul_le_mul_of_nonneg_left (q.early_error h.nonneg j) zero_le_two
  exact ⟨h1.trans (add_le_add le_rfl he),h2.trans (add_le_add le_rfl he)⟩

theorem late (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j)
    (hy : y ∈ Icc (M.transition j) (bandEnd q.A j)) :
    ‖M.compensated P a j W y‖ ≤ 4*‖zPath P a j 0‖ +
      (4*q.ee+2*q.leCost)*M.bandTail s η δ j ∧
    ‖M.compensated P a j W y-zPath P a j (M.transition j)‖ ≤
      4*q.lc*δ^M.k*‖zPath P a j 0‖+(2*q.ee+2*q.leCost)*M.bandTail s η δ j := by
  have hl := (q.small h.nonneg hs).2.2
  obtain ⟨h1,h2⟩ := h.late_compare q.lin q.coeff q.sq hj hl hy
  have he := (q.early h hs hj (right_mem_Icc.mpr (M.transition_nn j))).1
  have ht := q.late_error h.nonneg j
  change _ ≤ 2*(q.lc*δ^M.k)*_+_ at h2
  have hp := mul_nonneg q.lc_pos.le (rpow_nonneg h.nonneg M.k)
  have h3 := mul_le_mul_of_nonneg_left he hp
  have h4 := mul_le_mul_of_nonneg_right hl
    (mul_nonneg q.ee_pos.le (M.bandTail_nn s η h.nonneg j))
  exact ⟨by linarith only [h1,he,ht],by linarith only [h2,h3,h4,ht]⟩

end ComparisonData
end FLRW.Model
