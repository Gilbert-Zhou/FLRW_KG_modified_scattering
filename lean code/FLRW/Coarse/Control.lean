import FLRW.Wave.Paired

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}

def bandSize (M : Model d) (P : SquarePartition d) (s η δ : ℝ) (a : Amplitude d) (j : ℕ) :=
  ‖P.project j (a 0)‖+M.bandTail s η δ j

lemma bandSize_nn (M : Model d) (P : SquarePartition d) (s η : ℝ) (hd : 0 ≤ δ)
    (a : Amplitude d) (j : ℕ) : 0 ≤ M.bandSize P s η δ a j :=
  add_nonneg (norm_nonneg _) (M.bandTail_nn _ _ hd _)

lemma tail_le_size (M : Model d) (P : SquarePartition d) (s η δ : ℝ)
    (a : Amplitude d) (j : ℕ) : M.bandTail s η δ j ≤ M.bandSize P s η δ a j :=
  le_add_of_nonneg_left (norm_nonneg _)

lemma bandTail_antitone (M : Model d) (s : ℝ) (hd : 0 ≤ δ) (j : ℕ) (h : η ≤ c) :
    M.bandTail s c δ j ≤ M.bandTail s η δ j :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (freq_one _)
    (neg_le_neg (add_le_add le_rfl h))) (rpow_nonneg hd _)

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

lemma Apos : 0 < q.A := (div_pos (by norm_num) M.σ_pos).trans_le q.scale

lemma start (q : M.ComparisonData P s b η U) (j : ℕ) : M.transition j ≤ bandEnd q.A j :=
  end_ge q.scale j

lemma early_bound (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j)
    (hy : y ∈ Icc 0 (M.transition j)) :
    ‖P.project j (a y)‖ ≤ q.supCost*M.bandSize P s η δ a j :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans
    (q.sup_estimate h hs hj hy (left_mem_Icc.mpr (q.start j)))

lemma adjusted_bound (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j)
    (hy : y ∈ Icc (M.transition j) (bandEnd q.A j)) :
    ‖M.compensated P a j W y‖ ≤ q.supCost*M.bandSize P s η δ a j :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans
    (q.sup_estimate h hs hj (left_mem_Icc.mpr (M.transition_nn j)) hy)

def terminalCost := 2 + q.err
lemma terminalCost_pos : 0 < q.terminalCost := add_pos two_pos q.err_pos

lemma terminal_bound (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j) :
    ‖M.B P W j‖ ≤ q.terminalCost*M.bandSize P s η δ a j ∧
    ‖M.Y P W j‖ ≤ q.terminalCost*M.bandSize P s η δ a j := by
  have hx := norm_nonneg (P.project j (a 0))
  have he := M.bandTail_nn s η h.nonneg j
  have h1 := (abs_le.mp (q.compare_half h hs hj)).2
  have h2 := (abs_le.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (q.compare_Y h hs hj))).2
  have h3 := mul_le_mul_of_nonneg_right (q.small h.nonneg hs).1 hx
  have h4 := mul_nonneg q.err_pos.le hx
  unfold terminalCost bandSize
  constructor <;> linarith only [hx,he,h1,h2,h3,h4]

lemma chain (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j) (y : ℝ) :
    ‖M.phaseOp y W (P.project j W)‖ ≤ M.transferCost U*q.terminalCost*
      (1+|y-M.transition j|)*M.bandSize P s η δ a j := by
  have he := h.transfer_norm y (M.transition j)
  have ht := (M.transferOp y W (M.transition j)).le_of_opNorm_le he (M.Y P W j)
  have hb := ht.trans (mul_le_mul_of_nonneg_left (q.terminal_bound h hs hj).2
    ((norm_nonneg _).trans he))
  rw [Y,← mul_apply_eq_comp,M.transfer_phase h.limit_peak.1] at hb
  exact hb.trans_eq (by ring)

end ComparisonData
end FLRW.Model
