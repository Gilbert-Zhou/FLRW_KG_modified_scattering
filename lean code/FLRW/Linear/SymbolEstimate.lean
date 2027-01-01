import FLRW.Linear.ErrorScale

/-! A common two-region estimate, with a separate threshold for the velocity. -/
noncomputable section
open Real
namespace FLRW

def symbolConstant (R L b D U : ℝ) := R * L + |b| * D + (U * L + |b| * 2)

theorem symbolConstant_nonneg {R L b D U : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (hU : 0 ≤ U) : 0 ≤ symbolConstant R L b D U := by
  unfold symbolConstant
  positivity

theorem scaled_symbol_bound {A B : Mat₂} {a b R L D U x q p : ℝ}
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hx : 0 < x) (hq : 0 ≤ q) (hp : q ≤ p) (hp' : p ≤ 2)
    (hA : ‖A‖ ≤ L) (hB : ‖B‖ ≤ 2) (hAB : ‖A - B‖ ≤ D*x^2)
    (hab : |a-b| ≤ R*x^2) (ha : 1 ≤ x → |a| ≤ U*x^q) :
    ‖a • A - b • B‖ ≤ symbolConstant R L b D U * x ^ p := by
  have h1 : 0 ≤ R * L + |b| * D := by positivity
  have h2 : 0 ≤ U * L + |b| * 2 := by positivity
  rcases le_total x 1 with h|h
  · have hx2 : x^2 ≤ x^p := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge hx h hp'
    have he : a • A - b • B = (a-b) • A + b • (A - B) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [sub_apply,add_apply,smul_apply,sub_smul,smul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ ≤ R*x^2 * L + |b| * (D*x^2) :=
        add_le_add (mul_le_mul hab hA (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hAB (abs_nonneg _))
      _ = (R*L + |b| * D) * x^2 := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right h2) hx2 (sq_nonneg _) (add_nonneg h1 h2)
  · have hxq := Real.rpow_le_rpow_of_exponent_le h hp
    have hx1 := Real.one_le_rpow h hq
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    calc
      _ ≤ U*x^q * L + |b| * (2*x^q) :=
        add_le_add (mul_le_mul (ha h) hA (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (hB.trans (le_mul_of_one_le_right (by norm_num) hx1))
            (abs_nonneg _))
      _ = (U*L + |b| * 2) * x^q := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left h1) hxq (by positivity) (add_nonneg h1 h2)

namespace Model
open Plane
variable {d : ℕ} (M : Model d) {t : ℝ}

def oscillationError := M.actionError + 2 * (2 * M.m * M.σ)⁻¹

theorem oscillationError_pos : 0 < M.oscillationError := by
  have ha := M.actionError_pos
  have hm := M.mass
  have hs := M.σ_pos
  unfold oscillationError
  positivity

theorem actionForward_scale (ht : 0 ≤ t) (ξ : Space d) :
    ‖M.actionForward t ξ - rot (M.m*t)‖ ≤ M.oscillationError * M.errorScale t ξ ^ 2 := by
  rw [oscillationError,add_mul,mul_assoc 2]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (rot (M.linearPhase t ξ)) _).trans (add_le_add
    ((M.actionForward_error ht ξ).trans (mul_le_mul_of_nonneg_left (M.invT_le_scale_sq ht ξ)
      M.actionError_pos.le)) ((rot_diff _ _).trans (mul_le_mul_of_nonneg_left
        (M.phase_scale ht ξ) (by norm_num))))

theorem terminal_scale (ht : 0 ≤ t) (ξ : Space d) :
    ‖M.terminal t ξ - rot (-(M.m*t))‖ ≤ M.oscillationError * M.errorScale t ξ ^ 2 := by
  have he : M.terminalError ≤ M.actionError :=
    le_add_of_nonneg_right (mul_nonneg M.shearBound_pos.le M.normalBound_pos.le)
  rw [oscillationError,add_mul,mul_assoc 2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (rot (-M.linearPhase t ξ)) _).trans (add_le_add
    ((M.terminal_error ht ξ).trans (mul_le_mul he (M.invT_le_scale_sq ht ξ)
      (inv_nonneg.mpr (T_pos ht).le) M.actionError_pos.le)) ((rot_diff _ _).trans ?_))
  rw [neg_sub_neg,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (M.phase_scale ht ξ) (by norm_num)

end Model
end FLRW
