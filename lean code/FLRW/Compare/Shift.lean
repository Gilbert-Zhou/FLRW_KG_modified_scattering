import FLRW.Compare.Input

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}

def bandLinCost (M : Model d) (U : LowConstants) (C : ℝ) :=
  M.bandInput U * (√2*M.posBandCost) + C

lemma bandLinCost_pos (M : Model d) (U : LowConstants) (hc : 0 < C) : 0 < M.bandLinCost U C :=
  add_pos (mul_pos (M.bandInput_pos U) (mul_pos (by positivity) M.posBandCost_pos)) hc

lemma LowBounds.input_shift (h : M.LowBounds b U δ a W) (hc : M.CoeffEstimate U C)
    (hj : 1 ≤ j) (hO : M.WindowControl j y B O θ) (ht : exp (-M.coeffRate U*y) ≤ B)
    (P : SquarePartition d) :
    ‖M.DN (M.disp y (a y)) (M.disp y (zPath P a j y)) -
      M.DN (M.approxDisp y W) (M.C₀ (time y) (O (zPath P a j y)))‖ ≤
        M.bandLinCost U C*(δ^M.k*B*‖zPath P a j y‖) := by
  let v := M.C₀ (time y) (O (zPath P a j y))
  let f := M.disp y (a y)
  have h1 := hO.observe (h.z_mem P j hO.nn) (P.pairBand hj _)
  have := h.nonneg
  have := M.bandInput_pos U
  have := hc.pos
  have := hO.nonneg
  have h2 := (h.DN_obs hO.nn _).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hv : ‖v‖ ≤ ‖zPath P a j y‖ := (M.free_L2 _ _).trans_eq (hO.rot.iso _)
  have h3 := (h.DN_delta hc hO.nn v).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ht (by positivity)) hv (norm_nonneg _) (by positivity))
  rw [← DN_sub_arg] at h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (M.DN f v) _).trans
    ((add_le_add h2 h3).trans_eq ?_)
  unfold bandLinCost
  ring

lemma LowBounds.input_comparison (h : M.LowBounds b U δ a W)
    (he : M.BandLinearization P s b η A U.poly D)
    (hc : M.CoeffEstimate U C) (hj : 1 ≤ j) (hy : y ∈ Icc 0 (bandEnd A j))
    (hO : M.WindowControl j y B O θ) (ht : exp (-M.coeffRate U*y) ≤ B) :
    ‖M.bandForce P a j y -
      M.DN (M.approxDisp y W) (M.C₀ (time y) (O (zPath P a j y)))‖ ≤
        D*M.bandTail s (3*η) δ j + M.bandLinCost U C*(δ^M.k*B*‖zPath P a j y‖) :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h.force_diff he hj hy) (h.input_shift hc hj hO ht P))

end FLRW.Model
