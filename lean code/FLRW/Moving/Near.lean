import FLRW.Moving.Transfer

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

lemma chain_zero (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j) :
    ‖P.project j W‖ ≤ q.chainCost*(1+q.A)*logScale j*M.bandSize P s η δ a j := by
  have hz := q.chain h hs hj 0
  rw [M.phaseOp_zero h.limit_peak.1,ContinuousLinearMap.one_apply,zero_sub,abs_neg,
    abs_of_nonneg (M.transition_nn j)] at hz
  rw [mul_assoc q.chainCost]
  exact hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (band_window_log q.Apos.le (q.start j)) q.chainCost_pos.le) (M.bandSize_nn P _ _ h.nonneg a j))

lemma near_E (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {y}, y ∈ Icc 0 (bandEnd q.A j) →
      ‖(M.movingB P a y-M.B P W) j‖ ≤ C*M.bandSize P s η δ a j := by
  obtain ⟨C,hc,hC⟩ := q.rotated_near h hs hη
  refine ⟨C+q.supCost+q.terminalCost,add_pos (add_pos hc q.supCost_pos) q.terminalCost_pos,?_⟩
  intro j hj y hy
  have hm : min y (M.transition j) ∈ Icc 0 y :=
    ⟨le_min hy.1 (M.transition_nn j),min_le_left _ _⟩
  rw [Pi.sub_apply,movingB,moving_time]
  refine (norm_sub_le _ _).trans ((add_le_add ((hC hj hy hm).trans
    (add_le_add le_rfl (q.transfer_bound h hs hj hy))) (q.terminal_bound h hs hj).1).trans_eq ?_)
  ring

lemma near_F (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {y}, y ∈ Icc 0 (bandEnd q.A j) →
      ‖P.project j (M.R (-y) (a y)-W)‖ ≤ C*logScale j*M.bandSize P s η δ a j := by
  obtain ⟨C,hc,hC⟩ := q.rotated_near h hs hη
  have ha := q.Apos
  have hb := q.chainCost_pos
  have hz := q.zeroCost_pos
  refine ⟨C+q.zeroCost+q.chainCost*(1+q.A),by positivity,?_⟩
  intro j hj y hy
  have h1 := hC hj hy (left_mem_Icc.mpr hy.1)
  rw [zero_sub] at h1
  have hg := M.bandSize_nn P s η h.nonneg a j
  have h2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le (logScale_one j)) hg
  rw [P.project_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (h1.trans
    (add_le_add h2 (q.transfer_zero_bound h hs hj hy))) (q.chain_zero h hs hj)).trans_eq ?_)
  ring

lemma main_near (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hη : 0 < η)
    (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd q.A j)) :
    ‖P.project j (M.R y W)‖ ≤
      (q.D+q.chainCost*(1+q.A))*logScale j*M.bandSize P s η δ a j := by
  have hg := M.bandSize_nn P s η h.nonneg a j
  have h1 := (h.terminal_rotation q.lin q.scale hj hy).trans
    (mul_le_mul (le_mul_of_one_le_right q.lin.cost.le (logScale_one j))
      ((M.bandTail_antitone s h.nonneg j (by linarith : η ≤ 3*η)).trans
        (M.tail_le_size P s η δ a j)) (M.bandTail_nn _ _ h.nonneg _)
      (mul_pos q.lin.cost (logScale_pos _)).le)
  have ht : |y-M.transition j| ≤ bandEnd q.A j := by
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2,M.transition_nn j,q.start j]
  have h2 := (q.chain h hs hj y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (band_window_log q.Apos.le ht) q.chainCost_pos.le) hg)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  unfold chainCost
  ring

lemma near_G (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {y}, y ∈ Icc 0 (bandEnd q.A j) →
      ‖P.project j (a y-M.R y W)‖ ≤ C*logScale j*M.bandSize P s η δ a j := by
  have ha := q.Apos
  have hb := q.chainCost_pos
  have hz := q.nearCost_pos
  have hd := q.lin.cost
  refine ⟨q.nearCost*(1+q.A)+(q.D+q.chainCost*(1+q.A)),by positivity,?_⟩
  intro j hj y hy
  have h1 := (q.near_bound h hs hj hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (band_window_log q.Apos.le hy.2) hz.le)
      (M.bandSize_nn P _ _ h.nonneg a j))
  rw [P.project_sub]
  refine (norm_sub_le _ _).trans ((add_le_add h1 (q.main_near h hs hη hj hy)).trans_eq ?_)
  ring

end ComparisonData
end FLRW.Model
