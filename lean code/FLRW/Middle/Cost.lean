import FLRW.Middle.Bounds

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

def pfCost (M : Model d) (U : LowConstants) :=
  M.m⁻¹*(M.bandPrimConst*U.radius^M.k)
def rfCost (M : Model d) (U : LowConstants) :=
  M.m⁻¹*(M.bandSlowConst*(U.radius^M.k)^2+M.bandPrimConst*U.radius^M.k)
def mdCost (M : Model d) (U : LowConstants) :=
  (2*M.omegaLo)⁻¹*(M.bandMeanConst*U.radius^M.k)
def mrCost (M : Model d) (U : LowConstants) :=
  M.σ*M.mdCost U + (2*M.omegaLo)⁻¹*(2*|M.κ| *M.bandMeanConst*(U.radius^M.k)^2+
    2*(M.omegaHi*M.α)*M.mdCost U)

lemma pfCost_pos (M : Model d) (U : LowConstants) : 0 < M.pfCost U := by
  have := M.mass
  have := M.bandPrimConst_pos
  have := U.radius_pos
  unfold pfCost
  positivity
lemma rfCost_pos (M : Model d) (U : LowConstants) : 0 < M.rfCost U := by
  have := M.mass
  have := M.bandPrimConst_pos
  have := M.bandSlowConst_pos
  have := U.radius_pos
  unfold rfCost
  positivity
lemma mdCost_pos (M : Model d) (U : LowConstants) : 0 < M.mdCost U := by
  have := M.omegaLo_pos
  have := M.bandMeanConst_pos
  have := U.radius_pos
  unfold mdCost
  positivity
lemma mrCost_pos (M : Model d) (U : LowConstants) : 0 < M.mrCost U := by
  have := M.omegaLo_pos
  have := M.bandMeanConst_pos
  have := M.α_pos
  have := M.σ_pos
  have := M.omegaHi_pos
  have := M.mdCost_pos U
  unfold mrCost
  positivity

lemma LowBounds.radius_sq (h : M.LowBounds b U δ a W) :
    ((U.radius*δ)^M.k)^2 ≤ (U.radius^M.k)^2*δ^M.k := by
  rw [mul_rpow U.radius_pos.le h.nonneg,mul_pow,sq (δ^M.k)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (rpow_nonneg h.nonneg _) h.pow_unit) (sq_nonneg _)

lemma LowBounds.pf_norm (h : M.LowBounds b U δ a W) (y : ℝ) :
    ‖M.fastPrimitive W y‖ ≤ M.pfCost U * δ^M.k * exp (-y) := by
  have ht : 0 < M.timeFactor y := mul_pos (inv_pos.mpr M.mass) (exp_pos _)
  rw [fastPrimitive,norm_smul,Real.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left
    (M.primOp_le h.limit_peak.1 h.limit_peak.2 y) ht.le).trans_eq ?_
  rw [mul_rpow U.radius_pos.le h.nonneg,pfCost,timeFactor]
  ring

lemma LowBounds.rf_norm (h : M.LowBounds b U δ a W) (y : ℝ) :
    ‖M.fastResidual W y‖ ≤ M.rfCost U * δ^M.k * exp (-y) := by
  have ht : 0 < M.timeFactor y := mul_pos (inv_pos.mpr M.mass) (exp_pos _)
  have hs := (M.slowOp_le h.limit_peak.1 h.limit_peak.2 y).trans
    (mul_le_mul_of_nonneg_left h.radius_sq M.bandSlowConst_pos.le)
  rw [fastResidual,norm_smul,Real.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hs
    (M.primOp_le h.limit_peak.1 h.limit_peak.2 y))) ht.le).trans_eq ?_
  rw [mul_rpow U.radius_pos.le h.nonneg,rfCost,timeFactor]
  ring

end FLRW.Model
