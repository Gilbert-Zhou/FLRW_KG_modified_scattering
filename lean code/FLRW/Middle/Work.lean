import FLRW.Sylvester.Fast

noncomputable section
open Real Set Filter Topology
namespace FLRW.Middle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v g : E} {S T F H : E →L[ℝ] E} {t : ℝ}

def work (T : E →L[ℝ] E) (u v : E) := inner ℝ v (T u) + inner ℝ u (T v)
def quadratic (T : E →L[ℝ] E) (u : E) := inner ℝ u (T u)

lemma work_add (T : E →L[ℝ] E) (u v w : E) :
    work T u (v+w) = work T u v + work T u w := by
  simp only [work,inner_add_left,map_add,inner_add_right]
  ring

lemma work_add_op (S T : E →L[ℝ] E) (u v : E) :
    work (S+T) u v = work S u v + work T u v := by
  simp only [work,add_apply,inner_add_right]
  ring

lemma work_bound (T : E →L[ℝ] E) (u v : E) :
    |work T u v| ≤ 2*(‖T‖*‖v‖)*‖u‖ := by
  have h (w z : E) : |inner ℝ w (T z)| ≤ ‖w‖*(‖T‖*‖z‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (T.le_opNorm _) (norm_nonneg _))
  exact ((abs_add_le _ _).trans (add_le_add (h v u) (h u v))).trans_eq (by ring)

lemma quadratic_bound (T : E →L[ℝ] E) (u : E) :
    |quadratic T u| ≤ ‖T‖*‖u‖^2 :=
  ((abs_real_inner_le_norm u (T u)).trans (mul_le_mul_of_nonneg_left
      (T.le_opNorm _) (norm_nonneg _))).trans_eq (by ring)

lemma quadratic_deriv {B : ℝ → E →L[ℝ] E} {a : ℝ → E}
    (hB : HasDerivAt B T t) (ha : HasDerivAt a v t) :
    HasDerivAt (fun y => quadratic (B y) (a y))
      (quadratic T (a t) + work (B t) (a t) v) t := by
  have h := ha.inner ℝ (hB.clm_apply ha)
  rw [inner_add_right,add_assoc,add_comm (inner ℝ (a t) (B t v))] at h
  exact h

def modified (P Q : E →L[ℝ] E) (u : E) := ‖u‖^2 - 2*quadratic (P+Q) u

def changeRate (P Q R : E →L[ℝ] E) (u v g e : E) :=
  2*(inner ℝ u e - quadratic R u - work (P+Q) u v - work P u g)

/-- The fast and the Sylvester primitives have distinct boundary terms.
Only the latter cancels the mean, and only the former sees the large velocity. -/
lemma modified_deriv {P Q : ℝ → E →L[ℝ] E} {a : ℝ → E}
    (ha : HasDerivAt a (g+v) t) (hP : HasDerivAt P (F+S) t) (hQ : HasDerivAt Q T t)
    (hg : inner ℝ (a t) g = 0) (hm : work (Q t) (a t) g = quadratic H (a t)) :
    HasDerivAt (fun y => modified (P y) (Q y) (a y))
      (changeRate (P t) (Q t) (S+T) (a t) v g (v-(H+F) (a t))) t := by
  have h := ha.norm_sq.sub ((quadratic_deriv (hP.add hQ) ha).const_mul 2)
  have hw := work_add_op (P t) (Q t) (a t) g
  rw [hm] at hw
  change work ((P+Q) t) (a t) g = _ at hw
  rw [inner_add_right,hg,zero_add,work_add,hw] at h
  convert h using 1
  · rfl
  simp only [changeRate,quadratic,add_apply,inner_sub_right,inner_add_right,Pi.add_apply]
  ring

end FLRW.Middle
