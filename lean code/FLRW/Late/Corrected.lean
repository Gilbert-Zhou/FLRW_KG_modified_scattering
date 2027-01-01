import FLRW.Late.Estimate
import FLRW.Late.Decay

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

def compensated (M : Model d) (P : SquarePartition d) (a : Amplitude d)
    (j : ℕ) (W : CField d) (t : ℝ) :=
  M.transferOp (M.transition j) W t (zPath P a j t)

def lateModified (M : Model d) (P : SquarePartition d) (a : Amplitude d)
    (j : ℕ) (W : CField d) (t : ℝ) :=
  Late.modified (M.transferOp (M.transition j) W t) (M.fastPrimitive W t) (zPath P a j t)

def lateResidual (M : Model d) (P : SquarePartition d) (a : Amplitude d)
    (j : ℕ) (W : CField d) (t : ℝ) :=
  Late.residual (M.transferOp (M.transition j) W t) (M.meanOp W t)
    (M.fastPrimitive W t) (M.fastResidual W t) (zPath P a j t) (M.zSlope P a j t)
    (M.zSlope P a j t-M.totalOp W t (zPath P a j t))

lemma LowBounds.late_deriv (h : M.LowBounds b U δ a W) (P : SquarePartition d)
    (j : ℕ) (ht : 0 < t) :
    HasDerivAt (M.lateModified P a j W) (M.lateResidual P a j W t) t :=
  Late.modified_deriv (M.transfer_deriv h.limit_peak.1 (M.transition j) t)
    (M.fastPrimitive_deriv h.limit_peak.1 t) (h.z_deriv P j ht)

lemma LowBounds.comp_start (h : M.LowBounds b U δ a W) (P : SquarePartition d) (j : ℕ) :
    M.compensated P a j W (M.transition j) = zPath P a j (M.transition j) := by
  rw [compensated,M.transfer_self h.limit_peak.1]
  rfl

lemma LowBounds.comp_cont (h : M.LowBounds b U δ a W) (P : SquarePartition d) (j : ℕ) :
    ContinuousOn (M.compensated P a j W) forwardTime := by
  have hs : Continuous (M.transferOp (M.transition j) W) := continuous_iff_continuousAt.mpr
    (fun t => (M.transfer_diff h.limit_peak.1 _ t).continuousAt)
  exact hs.continuousOn.clm_apply (h.z_cont P j)

def coeffDecay (M : Model d) (U : LowConstants) (δ : ℝ) (j : ℕ) (t : ℝ) :=
  δ^M.k * exp (-M.lateRate U*(t-M.transition j))

lemma LowBounds.coeffDecay_le (h : M.LowBounds b U δ a W) (ht : M.transition j ≤ t) :
    M.coeffDecay U δ j t ≤ 1 :=
  mul_le_one₀ h.pow_unit (exp_pos _).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (M.lateRate_pos _).le) (sub_nonneg.mpr ht)))

lemma LowBounds.late_pf (h : M.LowBounds b U δ a W) (ht : M.transition j ≤ t) :
    ‖M.fastPrimitive W t‖ ≤ M.pfCost U * M.coeffDecay U δ j t := by
  have := h.nonneg
  have := M.pfCost_pos U
  rw [coeffDecay,← mul_assoc]
  exact (h.pf_norm _).trans (mul_le_mul_of_nonneg_left (late_fast_le U ht) (by positivity))

lemma LowBounds.late_rf (h : M.LowBounds b U δ a W) (ht : M.transition j ≤ t) :
    ‖M.fastResidual W t‖ ≤ M.rfCost U * M.coeffDecay U δ j t := by
  have := h.nonneg
  have := M.rfCost_pos U
  rw [coeffDecay,← mul_assoc]
  exact (h.rf_norm _).trans (mul_le_mul_of_nonneg_left (late_fast_le U ht) (by positivity))

end FLRW.Model
