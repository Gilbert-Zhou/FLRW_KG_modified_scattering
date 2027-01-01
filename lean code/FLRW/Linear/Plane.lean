import FLRW.Linear.Remainder
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Real rotations in the sup norm and the scalar perturbation of the oscillator. -/
noncomputable section
open Real Set
namespace FLRW

abbrev Plane := ℝ × ℝ
abbrev Mat₂ := Plane →L[ℝ] Plane

namespace Plane

def turn : Mat₂ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-(ContinuousLinearMap.fst ℝ ℝ ℝ))

def rot (θ : ℝ) : Mat₂ :=
  cos θ • ContinuousLinearMap.id ℝ Plane + sin θ • turn

def shear (r : ℝ) : Mat₂ :=
  r • ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

@[simp] theorem turn_apply (x : Plane) : turn x = (x.2,-x.1) := rfl

theorem rot_apply (θ : ℝ) (x : Plane) :
    rot θ x = (cos θ * x.1 + sin θ * x.2, cos θ * x.2 - sin θ * x.1) := by
  ext <;> simp [rot,sub_eq_add_neg]

@[simp] theorem shear_apply (r : ℝ) (x : Plane) : shear r x = (0,r*x.1) := by
  simp [shear,Prod.smul_mk]

theorem rot_continuous : Continuous rot := by
  unfold rot
  exact (continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const)

theorem shear_continuous : Continuous shear :=
  continuous_id.smul continuous_const

@[simp] theorem rot_neg_rot (θ : ℝ) (x : Plane) : rot (-θ) (rot θ x) = x := by
  ext <;> simp only [rot_apply,cos_neg,sin_neg]
  · linear_combination x.1 * (sin_sq_add_cos_sq θ)
  · linear_combination x.2 * (sin_sq_add_cos_sq θ)

@[simp] theorem rot_rot_neg (θ : ℝ) (x : Plane) : rot θ (rot (-θ) x) = x := by
  simpa only [neg_neg] using rot_neg_rot (-θ) x

theorem norm_turn (x : Plane) : ‖turn x‖ = ‖x‖ := by
  simp only [turn_apply,Prod.norm_def,norm_neg,max_comm ‖x.2‖]

theorem norm_rot (θ : ℝ) : ‖rot θ‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  simp only [rot,add_apply,smul_apply,
    ContinuousLinearMap.id_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_turn,Real.norm_eq_abs,Real.norm_eq_abs, two_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _))

theorem norm_shear (r : ℝ) : ‖shear r‖ ≤ |r| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
  rw [shear_apply,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    norm_mul, Real.norm_eq_abs r]
  exact mul_le_mul_of_nonneg_left (norm_fst_le _) (abs_nonneg _)

theorem rot_deriv {θ : ℝ → ℝ} {t w : ℝ} {u : ℝ → Plane} {v : Plane}
    {s : Set ℝ} (hθ : HasDerivWithinAt θ w s t) (hu : HasDerivWithinAt u v s t) :
    HasDerivWithinAt (fun y => rot (θ y) (u y))
      (w • turn (rot (θ t) (u t)) + rot (θ t) v) s t := by
  have h1 := (hθ.cos.mul hu.fst).add (hθ.sin.mul hu.snd)
  have h2 := (hθ.cos.mul hu.snd).sub (hθ.sin.mul hu.fst)
  simp only [rot_apply,turn_apply]
  convert h1.prodMk h2 using 1
  ext <;> simp <;> ring

end Plane
end FLRW
