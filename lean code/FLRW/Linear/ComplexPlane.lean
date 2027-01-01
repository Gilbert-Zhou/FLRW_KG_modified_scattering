import FLRW.Linear.Plane
import FLRW.PairField

/-! Real matrices acting on the real and imaginary columns of a Fourier pair. -/
noncomputable section
open MeasureTheory
namespace FLRW
namespace CPlane

def re : CPlane →L[ℝ] Plane :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

def im : CPlane →L[ℝ] Plane :=
  (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

def incl : Plane →L[ℝ] CPlane :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

def lift (A : Mat₂) : CPlane →L[ℝ] CPlane :=
  incl.comp (A.comp re) + Complex.I • incl.comp (A.comp im)

theorem re_apply (z : CPlane) : re z = (z.1.re,z.2.re) := rfl
theorem im_apply (z : CPlane) : im z = (z.1.im,z.2.im) := rfl
theorem incl_apply (x : Plane) : incl x = ((x.1:ℂ),(x.2:ℂ)) := rfl

theorem lift_apply (A : Mat₂) (z : CPlane) :
    lift A z = incl (A (re z)) + Complex.I • incl (A (im z)) := rfl

@[simp] theorem re_lift (A : Mat₂) (z : CPlane) : re (lift A z) = A (re z) := by
  rw [lift_apply,re_apply,incl_apply,incl_apply]
  ext <;> simp

@[simp] theorem im_lift (A : Mat₂) (z : CPlane) : im (lift A z) = A (im z) := by
  rw [lift_apply,im_apply,incl_apply,incl_apply]
  ext <;> simp

theorem ext_re_im {z w : CPlane} (h₁ : re z = re w) (h₂ : im z = im w) : z = w :=
  Prod.ext (Complex.ext (congrArg Prod.fst h₁) (congrArg Prod.fst h₂))
    (Complex.ext (congrArg Prod.snd h₁) (congrArg Prod.snd h₂))

@[simp] theorem lift_id (z : CPlane) : lift (ContinuousLinearMap.id ℝ Plane) z = z := by
  apply ext_re_im <;> simp

theorem lift_comp (A B : Mat₂) (z : CPlane) :
    lift (A.comp B) z = lift A (lift B z) := by
  apply ext_re_im <;> simp

theorem lift_cancel {A B : Mat₂} (h : ∀ x, A (B x) = x) (z : CPlane) :
    lift A (lift B z) = z := by
  apply ext_re_im <;> simp [h]

theorem lift_continuous : Continuous lift := by
  unfold lift
  exact (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).add
    ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).const_smul Complex.I)

theorem lift_add (A B : Mat₂) (z : CPlane) :
    lift (A+B) z = lift A z + lift B z := by
  apply ext_re_im <;> simp

theorem lift_smul (a : ℝ) (A : Mat₂) (z : CPlane) :
    lift (a • A) z = a • lift A z := by
  apply ext_re_im <;> simp

theorem lift_sub (A B : Mat₂) (z : CPlane) :
    lift (A-B) z = lift A z - lift B z := by
  apply ext_re_im <;> simp

end CPlane

def quadR (x : Plane) := x.1 ^ 2 + x.2 ^ 2

theorem norm_sq_le_quadR (x : Plane) : ‖x‖ ^ 2 ≤ quadR x := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,quadR]
  rcases le_total |x.1| |x.2| with h|h
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h,sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem quadR_le_norm_sq (x : Plane) : quadR x ≤ 2 * ‖x‖ ^ 2 := by
  rw [two_mul,quadR,← sq_abs x.1,← sq_abs x.2,← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2)

theorem quad_eq (z : CPlane) : quad z = quadR (CPlane.re z) + quadR (CPlane.im z) := by
  simp only [quad,Complex.sq_norm,Complex.normSq_apply,quadR,CPlane.re_apply,CPlane.im_apply]
  ring

theorem quadR_op {A : Mat₂} {L : ℝ} (h : ‖A‖ ≤ L) (x : Plane) :
    quadR (A x) ≤ 2 * L ^ 2 * quadR x := by
  refine (quadR_le_norm_sq _).trans ?_
  have hh := (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  rw [mul_assoc]
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (norm_sq_le_quadR x) (sq_nonneg _))

theorem quad_op {A : Mat₂} {L : ℝ} (h : ‖A‖ ≤ L) (z : CPlane) :
    quad (CPlane.lift A z) ≤ 2 * L ^ 2 * quad z := by
  rw [quad_eq,quad_eq z,CPlane.re_lift,CPlane.im_lift,mul_add]
  exact add_le_add (quadR_op h _) (quadR_op h _)

end FLRW
