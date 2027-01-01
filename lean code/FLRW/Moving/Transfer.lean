import FLRW.Moving.Tracking

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}

lemma band_window_log (ha : 0 ≤ A) (hy : y ≤ bandEnd A j) :
    1+y ≤ (1+A)*logScale j := by
  unfold logScale
  unfold bandEnd at hy
  linarith [logFreq_nn j]

lemma coord_time (ht : t ∈ Icc 0 y) : |t-y| ≤ y := by
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
  linarith [ht.1]

lemma moving_time (y x : ℝ) : -(max (y-x) 0) = min y x-y := by
  rcases le_total y x with ht|ht
  · rw [max_eq_right (sub_nonpos.mpr ht),min_eq_left ht,neg_zero,sub_self]
  rw [max_eq_left (sub_nonneg.mpr ht),min_eq_right ht,neg_sub]

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

lemma transfer_bound (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j)
    (hy : y ∈ Icc 0 (bandEnd q.A j)) :
    ‖M.transferOp (min y (M.transition j)) W y (P.project j (a y))‖ ≤
      q.supCost*M.bandSize P s η δ a j := by
  rcases le_total y (M.transition j) with ht|ht
  · rw [min_eq_left ht,M.transfer_self h.limit_peak.1]
    exact q.early_bound h hs hj ⟨hy.1,ht⟩
  rw [min_eq_right ht]
  exact q.adjusted_bound h hs hj ⟨ht,hy.2⟩

def zeroCost := M.transferCost U*(1+q.A)*q.supCost
lemma zeroCost_pos : 0 < q.zeroCost :=
  mul_pos (mul_pos (M.transferCost_pos U) (add_pos one_pos q.Apos)) q.supCost_pos

lemma transfer_zero_bound (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hj : 1 ≤ j)
    (hy : y ∈ Icc 0 (bandEnd q.A j)) :
    ‖M.transferOp 0 W y (P.project j (a y))‖ ≤
      q.zeroCost*logScale j*M.bandSize P s η δ a j := by
  let x := min y (M.transition j)
  have hx : 0 ≤ x := le_min hy.1 (M.transition_nn _)
  have hn := h.transfer_norm 0 x
  rw [zero_sub,abs_neg,abs_of_nonneg hx] at hn
  have h1 := hn.trans (mul_le_mul_of_nonneg_left (band_window_log q.Apos.le
    ((min_le_left y (M.transition j)).trans hy.2)) (M.transferCost_pos U).le)
  have h2 := (M.transferOp 0 W x).le_of_opNorm_le h1
    (M.transferOp x W y (P.project j (a y)))
  rw [← mul_apply_eq_comp,M.transfer_comp h.limit_peak.1] at h2
  refine (h2.trans (mul_le_mul_of_nonneg_left (q.transfer_bound h hs hj hy)
    ((norm_nonneg _).trans h1))).trans_eq ?_
  unfold zeroCost
  ring

lemma rotated_near (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {y t : ℝ}, y ∈ Icc 0 (bandEnd q.A j) →
    t ∈ Icc 0 y → ‖P.project j (M.R (t-y) (a y))‖ ≤
      C*M.bandSize P s η δ a j + ‖M.transferOp t W y (P.project j (a y))‖ := by
  obtain ⟨D,hd,hD⟩ := h.rotation_difference
  refine ⟨q.D+D*q.nearCost,add_pos q.lin.cost (mul_pos hd q.nearCost_pos),?_⟩
  intro j hj y t hy ht
  have hr := h.rot q.lin hj hy ((coord_time ht).trans hy.2)
  have h1 := hr.trans (mul_le_mul_of_nonneg_left
    ((M.bandTail_antitone s h.nonneg j (by linarith : η ≤ 3*η)).trans
      (M.tail_le_size P s η δ a j)) q.lin.cost.le)
  have hz := q.near_bound h hs hj hy
  rw [mul_comm q.nearCost, mul_assoc] at hz
  have he := hD hy.1 (coord_time ht) hz
  have h2 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 he)
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h2.trans_eq ?_) le_rfl)
  ring

end ComparisonData
end FLRW.Model
