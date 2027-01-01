import FLRW.Branch.Real

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}
open Plane

lemma quadR_rot (θ : ℝ) (x : Plane) : quadR (rot θ x) = quadR x := by
  simp only [quadR,rot_apply]
  linear_combination (x.1^2+x.2^2)*(Real.sin_sq_add_cos_sq θ)

lemma quadR_gap (x y : Plane) :
    |quadR x-quadR y| ≤ 2*‖x-y‖*(‖x‖+‖y‖) := by
  have hh {a b : ℝ} (h1 : ‖a-b‖ ≤ ‖x-y‖) (h2 : ‖a‖ ≤ ‖x‖) (h3 : ‖b‖ ≤ ‖y‖) :
      |a^2-b^2| ≤ ‖x-y‖*(‖x‖+‖y‖) := by
    rw [sq_sub_sq,abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs,mul_comm]
    exact mul_le_mul h1 ((norm_add_le _ _).trans (add_le_add h2 h3)) (norm_nonneg _) (norm_nonneg _)
  have h₁ := hh (a:=x.1) (b:=y.1) (norm_fst_le (x-y)) (norm_fst_le x) (norm_fst_le y)
  have h₂ := hh (a:=x.2) (b:=y.2) (norm_snd_le (x-y)) (norm_snd_le x) (norm_snd_le y)
  rw [quadR,quadR,add_sub_add_comm,mul_assoc,two_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

lemma matrix_rot_gap {A : Mat₂} {C D θ : ℝ} (ha : ‖A‖ ≤ C) (hh : ‖A-rot θ‖ ≤ D) (x : Plane) :
    |quadR (A x)-quadR x| ≤ 2*D*(C+2)*quadR x := by
  have hc := (norm_nonneg _).trans ha
  have hd := (norm_nonneg _).trans hh
  have h₁ := ((A-rot θ).le_opNorm x).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  have h₂ := (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h₃ := ((rot θ).le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_rot θ) (norm_nonneg _))
  have h := quadR_gap (A x) (rot θ x)
  rw [quadR_rot] at h
  refine h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add h₂ h₃) (by positivity) (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (norm_sq_le_quadR x)
    (by positivity : 0 ≤ 2*D*(C+2)))

lemma lift_rot_gap {A : Mat₂} {C D θ : ℝ} (ha : ‖A‖ ≤ C) (hh : ‖A-rot θ‖ ≤ D)
    (x : CPlane) : |quad (CPlane.lift A x)-quad x| ≤ 2*D*(C+2)*quad x := by
  rw [quad_eq,quad_eq x,CPlane.re_lift,CPlane.im_lift,add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (matrix_rot_gap ha hh _) (matrix_rot_gap ha hh _))

end FLRW
