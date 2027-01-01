import FLRW.Window.Trajectory
import FLRW.Sylvester.Derivative

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Sylvester
open Complex (I)
variable {d : ℕ} {U V : ROp d} {u v : CField d}

/-- Complex structure of the real Hilbert space of amplitudes. -/
def J (d : ℕ) : ROp d := I • (1 : ROp d)

lemma J_apply (u : CField d) : J d u = I • u := rfl

lemma J_sq (u : CField d) : J d (J d u) = -u := by
  rw [J_apply,J_apply,smul_smul,Complex.I_mul_I,neg_one_smul]

@[simp] lemma J_norm (u : CField d) : ‖J d u‖ = ‖u‖ := by
  rw [J_apply,norm_smul,Complex.norm_I,one_mul]

lemma J_inner (u v : CField d) :
    inner ℝ (J d u) (J d v) = inner ℝ u v := by
  have h := norm_add_sq_real (J d u) (J d v)
  rw [← map_add, J_norm, J_norm, J_norm] at h
  linarith [norm_add_sq_real u v]

lemma J_skew (u v : CField d) :
    inner ℝ (J d u) v = -inner ℝ u (J d v) := by
  rw [← J_inner (J d u) v, J_sq, inner_neg_left]

def bothSides {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] (a : E) : E →L[ℝ] E :=
  ContinuousLinearMap.mulLeftRight ℝ E a a

def antiPart (d : ℕ) : ROp d →L[ℝ] ROp d :=
  (1/2:ℝ) • ((1 : ROp d →L[ℝ] ROp d) +
    bothSides (J d))

lemma anti_apply (U : ROp d) (u : CField d) :
    antiPart d U u = (1/2:ℝ) • (U u + J d (U (J d u))) := rfl

lemma anti_anti (U : ROp d) : antiPart d U * J d = -(J d * antiPart d U) := by
  apply ContinuousLinearMap.ext
  intro z
  change antiPart d U (J d z) = -J d (antiPart d U z)
  rw [anti_apply,anti_apply,J_sq,map_neg,map_neg,map_smul,map_add,J_sq]
  module

lemma anti_norm (U : ROp d) : ‖antiPart d U‖ ≤ ‖U‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [anti_apply,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [J_norm]
  have h := U.le_opNorm (J d u)
  rw [J_norm] at h
  linarith [U.le_opNorm u]

lemma anti_inner (h : inner ℝ (J d u) (U (J d u)) = -inner ℝ u (U u)) :
    inner ℝ u (antiPart d U u) = inner ℝ u (U u) := by
  rw [anti_apply,real_inner_smul_right,inner_add_right]
  linarith [J_skew u (U (J d u))]

end FLRW.Sylvester
