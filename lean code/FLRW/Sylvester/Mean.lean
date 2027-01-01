import FLRW.Sylvester.ComplexStructure

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Sylvester
open Complex (I)

def meanOp (M : Model d) (W : CField d) (t : ℝ) := df (M.movingMean t) W
def meanRate (M : Model d) (W : CField d) (t : ℝ) := df (M.movingMeanRate t) W

lemma mean_deriv (M : Model d) (hW : Bounded W) (t : ℝ) :
    HasDerivAt (M.meanOp W) (M.meanRate W t) t :=
  df_deriv (F:=M.movingMean) hW (fun y => slice_cont M.movingMean_cont y)
    M.movingMeanRate_cont M.movingMean_deriv t

lemma mean_bound (M : Model d) (hW : Bounded W) (hL : supNorm W ≤ L) (t : ℝ) :
    ‖M.meanOp W t‖ ≤ M.bandMeanConst * L^M.k := by
  have := (supNorm_nonneg _).trans hL
  have := M.bandMeanConst_pos
  refine df_bound hW hL (slice_cont M.movingMean_cont t) (by positivity) ?_
  intro z hz
  exact (M.movingMean_le t z).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (norm_nonneg _) hz M.k_pos.le) M.bandMeanConst_pos.le)

lemma meanRate_bound (M : Model d) (hW : Bounded W) (hL : supNorm W ≤ L) (t : ℝ) :
    ‖M.meanRate W t‖ ≤ 2*|M.κ| * M.bandMeanConst * (L^M.k)^2 := by
  have := (supNorm_nonneg _).trans hL
  have := M.bandMeanConst_pos
  refine df_bound hW hL (slice_cont M.movingMeanRate_cont t) (by positivity) ?_
  intro z hz
  exact (M.movingMeanRate_le t z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (rpow_le_rpow (norm_nonneg _) hz M.k_pos.le) 2)
      (by positivity))

lemma powerD_symm (M : Model d) (z u v : ℂ) :
    inner ℝ u (M.powerD z v) = inner ℝ v (M.powerD z u) := by
  simp only [powerD,add_apply,smul_apply,ContinuousLinearMap.id_apply,shear_apply,
    inner_add_right,real_inner_smul_right]
  rw [real_inner_comm v u,real_inner_comm u z,real_inner_comm v z]
  ring

lemma meanD_J (M : Model d) (z v : ℂ) :
    I * M.meanD z v = M.κ • M.powerD z v := by
  rw [meanD,smul_apply,smul_eq_mul,← mul_assoc,← mul_assoc,mul_neg,Complex.I_mul_I,
    neg_neg,one_mul,Complex.real_smul]

lemma mean_J_symm (M : Model d) (hW : Bounded W) (t : ℝ) (u v : CField d) :
    inner ℝ u (J d (M.meanOp W t v)) = inner ℝ v (J d (M.meanOp W t u)) := by
  rw [J_apply,J_apply,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  have hf : Continuous (M.movingMean t) := slice_cont M.movingMean_cont t
  filter_upwards [df_ae hf hW u,df_ae hf hW v,Lp.coeFn_smul I (M.meanOp W t v),
    Lp.coeFn_smul I (M.meanOp W t u)] with x h1 h2 h3 h4
  rw [h3,h4,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,meanOp,h1,h2,
    movingMean,M.meanD_J,M.meanD_J,real_inner_smul_right,real_inner_smul_right,M.powerD_symm]

lemma mean_anti_inner (M : Model d) (hW : Bounded W) (t : ℝ) (u : CField d) :
    inner ℝ u (antiPart d (M.meanOp W t) u) = inner ℝ u (M.meanOp W t u) := by
  apply anti_inner
  rw [J_skew,M.mean_J_symm hW,J_inner]

end FLRW.Model
