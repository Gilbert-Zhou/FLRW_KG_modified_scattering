import FLRW.Periodic.Primitive

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}

namespace Model
open Periodic
variable (M : Model d)


def bandMeanConst := |M.κ| * M.p
def bandOscConst := M.oscillatoryConst*M.p
def bandPrimConst := M.primitiveConst*M.p
def bandSlowConst := |M.κ| * (M.bandOscConst + 2*M.bandPrimConst)

lemma bandMeanConst_pos : 0 < M.bandMeanConst :=
  mul_pos (abs_pos.mpr M.κ_ne_zero) M.p_pos
lemma bandOscConst_pos : 0 < M.bandOscConst := mul_pos M.oscillatoryConst_pos M.p_pos
lemma bandPrimConst_pos : 0 < M.bandPrimConst := mul_pos M.primitiveConst_pos M.p_pos
lemma bandSlowConst_pos : 0 < M.bandSlowConst :=
  mul_pos (abs_pos.mpr M.κ_ne_zero) (add_pos M.bandOscConst_pos
    (mul_pos (by norm_num) M.bandPrimConst_pos))

lemma meanD_le (z : ℂ) : ‖M.meanD z‖ ≤ M.bandMeanConst * ‖z‖^M.k := by
  rw [meanD,norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    bandMeanConst,mul_assoc]
  exact mul_le_mul_of_nonneg_left (M.powerD_norm z) (abs_nonneg _)

lemma fastD_le (φ y : ℝ) (z : ℂ) : ‖M.fastD φ y z‖ ≤ M.bandOscConst * ‖z‖^M.k := by
  simpa only [fastD,norm_phase,bandOscConst,mul_assoc] using
    M.oscillatoryD_norm (phase M.κ M.k y z) φ

lemma K₂_le (φ y : ℝ) (z : ℂ) : ‖M.K₂ φ y z‖ ≤ M.bandPrimConst * ‖z‖^M.k :=
  (turn_le _ _).trans (M.KD_norm z _)

lemma spinVelocity_abs (z : ℂ) : |M.spinVelocity z| = |M.κ| * ‖z‖^M.k := by
  rw [spinVelocity,abs_mul,abs_neg,abs_of_nonneg (rpow_nonneg (norm_nonneg z) M.k)]

lemma slowD_le (φ y : ℝ) (z : ℂ) : ‖M.slowD φ y z‖ ≤ M.bandSlowConst * (‖z‖^M.k)^2 := by
  unfold slowD
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left (M.fastD_le φ y z) (abs_nonneg _))
    ((turnRate_le _ _ _).trans (mul_le_mul_of_nonneg_left (M.KD_norm z _) (by positivity)))).trans_eq ?_
  rw [M.spinVelocity_abs,bandSlowConst,bandPrimConst]
  ring

end Model
end FLRW
