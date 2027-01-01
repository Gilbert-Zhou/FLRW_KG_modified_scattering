import FLRW.Linear.Joint
import FLRW.Linear.ComplexPlane

/-! Uniform forward and backward estimates in the physical action coordinates. -/
noncomputable section
open Real Set
namespace FLRW.Model
open Plane Volterra

variable {d : ℕ} (M : Model d) {t : ℝ}

def actionMap (t : ℝ) (ξ : Space d) : Mat₂ :=
  (M.rootRatio t ξ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((M.rootProduct t ξ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)

def correction (t : ℝ) (ξ : Space d) := M.shift t ξ / M.omega t ξ
def shearBound : ℝ := M.α / 2 / M.m
def normalBound : ℝ := 2 * exp M.coeffBound
def actionBound : ℝ := (1 + M.shearBound) * M.normalBound

theorem shearBound_pos : 0 < M.shearBound :=
  div_pos (div_pos M.α_pos (by norm_num)) M.mass
theorem normalBound_pos : 0 < M.normalBound := mul_pos (by norm_num) (exp_pos _)
theorem actionBound_pos : 0 < M.actionBound :=
  mul_pos (add_pos zero_lt_one M.shearBound_pos) M.normalBound_pos

theorem correction_bound (ht : 0 ≤ t) (ξ : Space d) :
    |M.correction t ξ| ≤ M.shearBound * (T t)⁻¹ := by
  rw [correction,shearBound,abs_div,abs_of_pos (M.omega_pos ht ξ),div_mul_eq_mul_div]
  have ha := M.α_pos
  have hT := T_pos ht
  exact div_le_div₀ (by positivity) (M.shift_bound ht ξ) M.mass (M.mass_le_omega ht ξ)

theorem correction_le (ht : 0 ≤ t) (ξ : Space d) :
    |M.correction t ξ| ≤ M.shearBound :=
  (M.correction_bound ht ξ).trans (mul_le_of_le_one_right M.shearBound_pos.le
    (inv_le_one_of_one_le₀ (one_le_T ht)))

theorem actionMap_apply (t : ℝ) (ξ : Space d) (x : Plane) :
    M.actionMap t ξ x = (M.rootRatio t ξ * x.1,x.2 / M.rootProduct t ξ) := by
  ext <;> simp [actionMap,div_eq_inv_mul]

theorem normal_bound (ht : 0 ≤ t) (ξ : Space d) :
    ‖M.normal t ξ‖ ≤ M.normalBound :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (norm_rot _)
    (M.coeff_controlled.J_bound ht ξ) (norm_nonneg _) (by norm_num))

theorem terminal_bound (ht : 0 ≤ t) (ξ : Space d) :
    ‖M.terminal t ξ‖ ≤ M.normalBound := by
  rw [normalBound,mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (M.coeff_controlled.K_bound ht ξ) (norm_rot _) (norm_nonneg _) (exp_pos _).le)

def actionForward (t : ℝ) (ξ : Space d) : Mat₂ :=
  (M.actionMap t ξ).comp (M.evolve t ξ)

def actionBackward (t : ℝ) (ξ : Space d) : Mat₂ :=
  (M.terminal t ξ).comp (ContinuousLinearMap.id ℝ Plane + shear (M.correction t ξ))

theorem actionForward_eq (ht : 0 ≤ t) (ξ : Space d) :
    M.actionForward t ξ =
    (ContinuousLinearMap.id ℝ Plane - shear (M.correction t ξ)).comp (M.normal t ξ) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [actionForward,ContinuousLinearMap.comp_apply,M.actionMap_apply,
    M.evolve_snd,M.evolve_fst,ContinuousLinearMap.comp_apply,sub_apply,
    ContinuousLinearMap.id_apply,shear_apply,correction,← M.root_mul ht]
  have ha := M.rootRatio_pos ht ξ
  have hb := M.rootProduct_pos ht ξ
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> field_simp <;> ring

theorem actionBackward_eq (ht : 0 ≤ t) (ξ : Space d) :
    (M.actionBackward t ξ).comp (M.actionMap t ξ) = M.identify t ξ := by
  apply ContinuousLinearMap.ext
  intro x
  rw [actionBackward,identify,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  apply congrArg (M.terminal t ξ)
  rw [add_apply,ContinuousLinearMap.id_apply,shear_apply,M.actionMap_apply,M.prepare_apply,
    correction,← M.root_mul ht]
  have ha := M.rootRatio_pos ht ξ
  have hb := M.rootProduct_pos ht ξ
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> field_simp <;> ring

theorem actionForward_bound (ht : 0 ≤ t) (ξ : Space d) :
    ‖M.actionForward t ξ‖ ≤ M.actionBound := by
  rw [M.actionForward_eq ht,actionBound]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
    ((norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((norm_shear _).trans (M.correction_le ht ξ)))) (M.normal_bound ht ξ)
      (norm_nonneg _) (add_nonneg zero_le_one M.shearBound_pos.le))

theorem actionBackward_bound (ht : 0 ≤ t) (ξ : Space d) :
    ‖M.actionBackward t ξ‖ ≤ M.actionBound := by
  rw [actionBackward,actionBound,mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (M.terminal_bound ht ξ)
    ((norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((norm_shear _).trans (M.correction_le ht ξ))))
    (norm_nonneg _) M.normalBound_pos.le)

end FLRW.Model
