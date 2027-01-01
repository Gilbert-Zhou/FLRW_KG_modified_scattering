import FLRW.Late.Transfer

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

lemma phaseOp_le (M : Model d) (t : ℝ) (hW : Bounded W) (hL : supNorm W ≤ L) :
    ‖M.phaseOp t W‖ ≤ 1+|M.κ| * M.k * |t| * L^M.k := by
  have := M.k_pos
  have := (supNorm_nonneg _).trans hL
  refine df_bound hW hL (M.phaseD_cont t) (by positivity) ?_
  intro z hz
  exact (M.phaseD_norm t z).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) hz M.k_pos.le) (by positivity)))

def transferCost (M : Model d) (U : LowConstants) :=
  1+|M.κ| * M.k * U.radius^M.k

lemma transferCost_pos (M : Model d) (U : LowConstants) : 0 < M.transferCost U := by
  have := M.k_pos
  have := U.radius_pos
  unfold transferCost
  positivity

lemma LowBounds.transfer_norm (h : M.LowBounds b U δ a W) (s t : ℝ) :
    ‖M.transferOp s W t‖ ≤ M.transferCost U*(1+|s-t|) := by
  have hh := h.limit_peak
  have hs : supNorm (M.R t W) ≤ U.radius := by
    rw [M.R_supNorm]
    exact hh.2.trans (mul_le_of_le_one_right U.radius_pos.le h.unit)
  refine (M.phaseOp_le _ ((M.R_bounded t W).mpr hh.1) hs).trans ?_
  have hk := M.k_pos
  have hr := U.radius_pos
  unfold transferCost
  linarith [show 0 ≤ |M.κ| * M.k * U.radius^M.k by positivity,abs_nonneg (s-t)]

lemma LowBounds.transfer_recover (h : M.LowBounds b U δ a W) {t s : ℝ}
    (ht : s ≤ t) (hv : ‖M.transferOp s W t v‖ ≤ X) :
    ‖v‖ ≤ M.transferCost U*(1+(t-s))*X := by
  have he : M.transferOp t W s (M.transferOp s W t v) = v :=
    DFunLike.congr_fun ((M.transfer_comp h.limit_peak.1 t s t).trans
      (M.transfer_self h.limit_peak.1 t)) v
  have h1 := h.transfer_norm t s
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at h1
  conv_lhs => rw [← he]
  exact ((M.transferOp t W s).le_of_opNorm_le h1 _).trans
    (mul_le_mul_of_nonneg_left hv ((norm_nonneg _).trans h1))

lemma LowBounds.mean_norm (h : M.LowBounds b U δ a W) (t : ℝ) :
    ‖M.meanOp W t‖ ≤ M.bandMeanConst * U.radius^M.k :=
  M.mean_bound h.limit_peak.1 (h.limit_peak.2.trans
    (mul_le_of_le_one_right U.radius_pos.le h.unit)) t

end FLRW.Model
