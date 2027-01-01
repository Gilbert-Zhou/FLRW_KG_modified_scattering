import FLRW.Late.Bounds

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

lemma LowBounds.decay_product (h : M.LowBounds b U δ a W)
    (hk : SquareDecay (M.lateRate U) K) (ht : M.transition j ≤ t) (hx : 0 ≤ X) :
    (M.transferCost U*(1+(t-M.transition j)))^2*M.coeffDecay U δ j t*X ≤
      M.transferCost U^2*K*(δ^M.k*X)*exp (-(M.lateRate U/2)*(t-M.transition j)) := by
  have := h.nonneg
  have hh := mul_le_mul_of_nonneg_left (hk.decay _ (sub_nonneg.mpr ht))
    (show 0 ≤ M.transferCost U^2*δ^M.k*X by positivity)
  unfold coeffDecay
  linarith

lemma LowBounds.endpoint (h : M.LowBounds b U δ a W)
    (hk : SquareDecay (M.lateRate U) K) (ht : M.transition j ≤ t)
    (hX : ‖M.compensated P a j W t‖ ≤ X) :
    ‖M.compensated P a j W t-M.lateModified P a j W t‖ ≤
      M.pfCost U * (M.transferCost U^2*K*(δ^M.k*X)) := by
  have := hk.pos
  have hx := (norm_nonneg _).trans hX
  have := h.nonneg
  exact (h.late_boundary ht hX).trans (mul_le_mul_of_nonneg_left
    ((h.decay_product hk ht hx).trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (half_pos (M.lateRate_pos U)).le) (sub_nonneg.mpr ht)))))
    (M.pfCost_pos U).le)

lemma LowBounds.integral (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (hk : SquareDecay (M.lateRate U) K) (hj : 1 ≤ j)
    (hy : y ∈ Icc (M.transition j) (bandEnd A j))
    (hX : ∀ t ∈ Icc (M.transition j) (bandEnd A j), ‖M.compensated P a j W t‖ ≤ X) :
    ‖M.lateModified P a j W y-M.lateModified P a j W (M.transition j)‖ ≤
      M.lateCost U D C * (M.transferCost U^2*K*(δ^M.k*X)*(1/(M.lateRate U/2)) +
        M.transferCost U*(1+bandEnd A j)*M.bandTail s (3*η) δ j*(y-M.transition j)) := by
  have h0 := M.transition_nn j
  have ht := (M.firstTime_pos hj).trans_le (M.firstTime_le j)
  have hx := (norm_nonneg _).trans (hX _ hy)
  have := hk.pos
  have := h.nonneg
  have hL := (M.lateCost_pos U he.cost hc.pos).le
  have hacc := (((shifted_acc (M.lateRate_pos U) (M.transition j) y).mul
    (show 0 ≤ M.transferCost U^2*K*(δ^M.k*X) by positivity)).add
    (Accumulation.const _ _ (M.transferCost U*(1+bandEnd A j)*M.bandTail s (3*η) δ j))).mul hL
  refine hacc.change (g:=M.lateResidual P a j W) hy.1
    (fun t hty => (h.late_deriv P j (ht.trans_le hty.1)).continuousAt.continuousWithinAt)
    (fun t hty => h.late_deriv P j (ht.trans hty.1)) ?_
  intro t hty
  have hm : t ∈ Icc (M.transition j) (bandEnd A j) := ⟨hty.1.le,hty.2.le.trans hy.2⟩
  exact (h.late_residual he hc hj hm (hX _ hm)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.decay_product hk hm.1 hx) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hm.2]) (M.transferCost_pos U).le)
      (M.bandTail_nn _ _ h.nonneg _))) hL)

end FLRW.Model
