import FLRW.Middle.Cost

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Sylvester
open Complex (I)
open Middle

lemma J_mul_norm (S : ROp d) : ‖J d * S‖ ≤ ‖S‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖J d (S v)‖ ≤ _
  rw [J_norm]
  exact S.le_opNorm _

lemma LowBounds.md_norm (h : M.LowBounds b U δ a W) (hy : M.firstTime j ≤ y) :
    ‖M.diagonal j W y‖ ≤ M.mdCost U * δ^M.k := by
  refine ((diagonal_norm hy W).trans (mul_le_mul_of_nonneg_left
    (M.mean_bound h.limit_peak.1 h.limit_peak.2 y)
    (by have := M.omegaLo_pos; positivity))).trans_eq ?_
  rw [mul_rpow U.radius_pos.le h.nonneg,mdCost]
  ring

lemma LowBounds.pm_norm (h : M.LowBounds b U δ a W) (hy : M.firstTime j ≤ y) :
    ‖M.meanPrimitive j W y‖ ≤ M.mdCost U * δ^M.k * (M.oscScale j y)⁻¹ := by
  have hp := inv_pos.mpr (M.oscScale_pos j y)
  rw [meanPrimitive,norm_smul,Real.norm_of_nonneg hp.le,mul_comm]
  exact mul_le_mul_of_nonneg_right ((J_mul_norm _).trans (h.md_norm hy)) hp.le

lemma LowBounds.rm_norm (h : M.LowBounds b U δ a W) (hy : M.firstTime j ≤ y) :
    ‖M.meanPrimitiveRate j W y‖ ≤ M.mrCost U * δ^M.k * (M.oscScale j y)⁻¹ := by
  have hp := inv_pos.mpr (M.oscScale_pos j y)
  rw [meanPrimitiveRate,norm_smul,Real.norm_of_nonneg hp.le,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hp.le
  have := M.omegaHi_pos
  have := M.omegaLo_pos
  have := M.α_pos
  have := M.bandMeanConst_pos
  have he := (M.meanRate_bound h.limit_peak.1 h.limit_peak.2 y).trans
    (mul_le_mul_of_nonneg_left h.radius_sq (by positivity))
  have hd := (diagonalRate_norm hy W).trans (mul_le_mul_of_nonneg_left
    (add_le_add he (mul_le_mul_of_nonneg_left (h.md_norm hy) (by positivity))) (by positivity))
  refine ((J_mul_norm _).trans ((norm_add_le _ _).trans (add_le_add (show _ ≤ M.σ * (M.mdCost U*δ^M.k) from ?_) hd))).trans_eq ?_
  · rw [norm_smul,Real.norm_of_nonneg M.σ_pos.le]
    exact mul_le_mul_of_nonneg_left (h.md_norm hy) M.σ_pos.le
  · unfold mrCost
    ring

lemma gyro_norm (M : Model d) (j : ℕ) (y : ℝ) (v : CField d) :
    ‖M.gyro j y v‖ ≤ M.oscScale j y * (M.omegaHi*‖v‖) := by
  have hp := M.oscScale_pos j y
  rw [gyro,norm_smul,Real.norm_of_nonneg hp.le,J_norm]
  exact mul_le_mul_of_nonneg_left ((M.freqOp j y).le_of_opNorm_le (M.freqOp_norm j y) v) hp.le

end FLRW.Model
