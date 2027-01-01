import FLRW.Coarse.Control

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
lemma paraOrder_one (M : Model d) : 1 ≤ M.paraOrder := by
  unfold paraOrder
  linarith [M.k_pos,M.p_pos]

lemma LowBounds.rot_global (h : M.LowBounds b U δ a W)
    (hk : M.BandBounds P s b η U.poly 1 K) (hy : 0 ≤ y) (hj : 1 ≤ j) :
    ‖P.project j (M.R y W)-M.phaseOp y W (P.project j W)‖ ≤
      K*(1+y)^M.paraOrder*M.bandTail s (4*η) δ j := by
  have : 0 ≤ δ := h.nonneg
  have := U.poly_pos
  have hX : 1 ≤ 1+y := by linarith
  refine (hk.rot hj h.nonneg h.unit hX (h.poly.terminal.mono
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hX)))
    (t:=y) (by rw [abs_of_nonneg hy];linarith)).trans_eq ?_
  unfold bandError bandTail
  ring

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

def nearCost := (1+M.transferCost U)*q.supCost
lemma nearCost_pos : 0 < q.nearCost :=
  mul_pos (add_pos one_pos (M.transferCost_pos U)) q.supCost_pos

lemma near_bound (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j)
    (hy : y ∈ Icc 0 (bandEnd q.A j)) :
    ‖P.project j (a y)‖ ≤ q.nearCost*(1+y)*M.bandSize P s η δ a j := by
  have hg := M.bandSize_nn P s η h.nonneg a j
  have hu := M.transferCost_pos U
  have he := q.supCost_pos
  rcases le_total y (M.transition j) with ht|ht
  · refine (q.early_bound h hs hj ⟨hy.1,ht⟩).trans (mul_le_mul_of_nonneg_right ?_ hg)
    exact (le_mul_of_one_le_left he.le (show 1 ≤ 1+M.transferCost U by linarith)).trans
      (le_mul_of_one_le_right q.nearCost_pos.le (le_add_of_nonneg_right hy.1))
  have hz := h.transfer_recover (v:=zPath P a j y) ht (q.adjusted_bound h hs hj ⟨ht,hy.2⟩)
  refine hz.trans ?_
  unfold nearCost
  rw [show (1+M.transferCost U)*q.supCost*(1+y)*M.bandSize P s η δ a j =
    (1+M.transferCost U)*(1+y)*(q.supCost*M.bandSize P s η δ a j) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_left one_pos.le)
    (add_le_add le_rfl (sub_le_self _ (M.transition_nn _))) (by linarith) (by positivity))
      (by positivity)

lemma after_error (h : M.LowBounds b U δ a W) (hy : bandEnd q.A j ≤ y) :
    ‖a y-M.R y W‖ ≤ U.err*M.bandTail s (3*η) δ j := by
  have ht := ((M.transition_nn j).trans (q.start j)).trans hy
  have := U.err_pos
  have := h.nonneg
  rw [bandTail,← mul_assoc]
  exact (h.error y ht).trans (mul_le_mul_of_nonneg_left
    ((exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy (neg_nonpos.mpr U.decay_pos.le))).trans
      (end_exp q.damp j)) (by positivity))

def chainCost := M.transferCost U*q.terminalCost
lemma chainCost_pos : 0 < q.chainCost := mul_pos (M.transferCost_pos U) q.terminalCost_pos

lemma far_bound (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j)
    (hk : M.BandBounds P s b η U.poly 1 K) (hη : 0 < η) (hy : bandEnd q.A j ≤ y) :
    ‖P.project j (a y)‖ ≤ q.chainCost*(1+y)*M.bandSize P s η δ a j +
      (U.err+K)*(1+y)^M.paraOrder*M.bandTail s (3*η) δ j := by
  have ht := (q.start j).trans hy
  have hp := (M.transition_nn j).trans ht
  have hg := M.bandSize_nn P s η h.nonneg a j
  have hb := M.bandTail_nn s (3*η) h.nonneg j
  have hu := U.err_pos
  have he := hk.pos
  have h1 : 1 ≤ (1+y)^M.paraOrder := one_le_rpow (by linarith) M.paraOrder_pos.le
  have hc := q.chain h hs hj y
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hc
  have h2 := hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sub_le_self _ (M.transition_nn j))) q.chainCost_pos.le) hg)
  have h3 := (h.rot_global hk hp hj).trans (mul_le_mul_of_nonneg_left
    (M.bandTail_antitone s h.nonneg j (show 3*η ≤ 4*η by linarith)) (by positivity))
  have h4 := (P.project_norm_le j _).trans ((q.after_error h hy).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hu.le h1) hb))
  rw [P.project_sub] at h4
  refine (norm_le_norm_sub_add _ (P.project j (M.R y W))).trans ?_
  have h5 := norm_le_norm_sub_add (P.project j (M.R y W)) (M.phaseOp y W (P.project j W))
  unfold chainCost at *
  linarith only [h2,h3,h4,h5]

end ComparisonData
end FLRW.Model
