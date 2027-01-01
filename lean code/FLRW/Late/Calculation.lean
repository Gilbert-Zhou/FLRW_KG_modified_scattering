import FLRW.Late.Norm

noncomputable section
open Real Set Filter Topology
namespace FLRW.Late
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R A B : E →L[ℝ] E} {u v e : E} {t : ℝ}

def modified (Q P : E →L[ℝ] E) (u : E) := Q (u - P u)
def residual (Q A P R : E →L[ℝ] E) (u v e : E) := Q (e - R u - P v + A (P u))

lemma modified_deriv {S T : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (hS : HasDerivAt S (-(S t * A)) t) (hT : HasDerivAt T (B+R) t)
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun y => modified (S y) (T y) (f y))
      (residual (S t) A (T t) R (f t) v (v-(A+B) (f t))) t := by
  have h := hS.clm_apply (hf.sub (hT.clm_apply hf))
  convert h using 1
  · rfl
  simp only [residual,Pi.sub_apply,neg_apply,ContinuousLinearMap.mul_apply,add_apply,map_add,map_sub]
  abel

lemma residual_bound (Q A P R : E →L[ℝ] E) (u v e : E) :
    ‖residual Q A P R u v e‖ ≤
      ‖Q‖ * (‖e‖+‖R‖*‖u‖+‖P‖*‖v‖+‖A‖*(‖P‖*‖u‖)) := by
  refine (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add le_rfl (R.le_opNorm u))) (P.le_opNorm v)))
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _))))

lemma modified_bound (Q P : E →L[ℝ] E) (u : E) :
    ‖Q u - modified Q P u‖ ≤ ‖Q‖*(‖P‖*‖u‖) := by
  rw [modified,map_sub,sub_sub_cancel]
  exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _))

end FLRW.Late
