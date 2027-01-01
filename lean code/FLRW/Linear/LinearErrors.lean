import FLRW.Linear.RootError
import FLRW.Linear.SymbolEstimate

/-! (2.5) before integration. The unused coordinate of each matrix will be projected away. -/
noncomputable section
open Real
namespace FLRW.Model
open Plane

variable {d : ℕ} (M : Model d) {t a : ℝ}

def posError (t : ℝ) (ξ : Space d) : Mat₂ :=
  (M.rootRatio t ξ)⁻¹ • M.actionForward t ξ - rot (M.m*t)

def velError (t : ℝ) (ξ : Space d) : Mat₂ :=
  M.rootProduct t ξ • M.actionForward t ξ - M.m • rot (M.m*t)

def forceError (t : ℝ) (ξ : Space d) : Mat₂ :=
  (M.rootProduct t ξ)⁻¹ • M.terminal t ξ - M.m⁻¹ • rot (-(M.m*t))

def posConstant := symbolConstant ((2*M.m)⁻¹ / M.m) M.actionBound 1 M.oscillationError 1
def velConstant := symbolConstant ((2*M.m)⁻¹) M.actionBound M.m M.oscillationError (M.m + 1)
def forceConstant := symbolConstant ((2*M.m)⁻¹ / M.m^2) M.normalBound M.m⁻¹ M.oscillationError M.m⁻¹

theorem posConstant_nonneg : 0 ≤ M.posConstant := by
  have hm := M.mass
  exact symbolConstant_nonneg (by positivity) M.actionBound_pos.le M.oscillationError_pos.le zero_le_one

theorem velConstant_nonneg : 0 ≤ M.velConstant := by
  have hm := M.mass
  exact symbolConstant_nonneg (by positivity) M.actionBound_pos.le M.oscillationError_pos.le
    (by positivity)

theorem forceConstant_nonneg : 0 ≤ M.forceConstant := by
  have hm := M.mass
  exact symbolConstant_nonneg (by positivity) M.normalBound_pos.le M.oscillationError_pos.le
    (by positivity)

theorem posError_bound (ht : 0 ≤ t) (ξ : Space d) (ha : 0 ≤ a) (ha' : a ≤ 2) :
    ‖M.posError t ξ‖ ≤ M.posConstant * M.errorScale t ξ ^ a := by
  have hm := M.mass
  have h := scaled_symbol_bound (by positivity : 0 ≤ (2*M.m)⁻¹ / M.m) M.actionBound_pos.le
    M.oscillationError_pos.le zero_le_one (M.errorScale_pos ht ξ) (le_refl (0:ℝ)) ha ha'
      (M.actionForward_bound ht ξ) (norm_rot _) (M.actionForward_scale ht ξ)
      (M.positionScale_error ht ξ) (fun _ => by
        rw [rpow_zero,one_mul,abs_of_pos (inv_pos.mpr (M.rootRatio_pos ht ξ))]
        exact inv_le_one_of_one_le₀ (M.rootRatio_ge_one ht ξ))
  rw [one_smul] at h
  exact h

theorem velError_bound (ht : 0 ≤ t) (ξ : Space d) (ha : 1/2 ≤ a) (ha' : a ≤ 2) :
    ‖M.velError t ξ‖ ≤ M.velConstant * M.errorScale t ξ ^ a := by
  have hm := M.mass
  apply scaled_symbol_bound (by positivity : 0 ≤ (2*M.m)⁻¹) M.actionBound_pos.le
    M.oscillationError_pos.le (by positivity : 0 ≤ M.m+1) (M.errorScale_pos ht ξ)
    (by norm_num) ha ha' (M.actionForward_bound ht ξ) (norm_rot _) (M.actionForward_scale ht ξ)
    (M.velocityScale_error ht ξ)
  intro hh
  rw [abs_of_pos (M.rootProduct_pos ht ξ)]
  exact M.velocityScale_high ht ξ hh

theorem forceError_bound (ht : 0 ≤ t) (ξ : Space d) (ha : 0 ≤ a) (ha' : a ≤ 2) :
    ‖M.forceError t ξ‖ ≤ M.forceConstant * M.errorScale t ξ ^ a := by
  have hm := M.mass
  apply scaled_symbol_bound (by positivity : 0 ≤ (2*M.m)⁻¹ / M.m^2) M.normalBound_pos.le
    M.oscillationError_pos.le (inv_pos.mpr hm).le (M.errorScale_pos ht ξ)
    (le_refl (0:ℝ)) ha ha' (M.terminal_bound ht ξ) (norm_rot _) (M.terminal_scale ht ξ)
    (M.forceScale_error ht ξ)
  intro _
  rw [rpow_zero,mul_one,abs_of_pos (inv_pos.mpr (M.rootProduct_pos ht ξ))]
  simpa only [one_div] using one_div_le_one_div_of_le hm (M.rootProduct_ge_mass ht ξ)

theorem posError_fst (ht : 0 ≤ t) (ξ : Space d) (b : Plane) :
    (M.posError t ξ b).1 = (M.evolve t ξ b).1 - (rot (M.m*t) b).1 := by
  have hp := M.rootRatio_pos ht ξ
  simp only [posError,actionForward,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
    M.actionMap_apply,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,inv_mul_cancel_left₀ hp.ne']

theorem velError_snd (ht : 0 ≤ t) (ξ : Space d) (b : Plane) :
    (M.velError t ξ b).2 = (M.evolve t ξ b).2 - M.m * (rot (M.m*t) b).2 := by
  have hp := M.rootProduct_pos ht ξ
  simp only [velError,actionForward,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
    M.actionMap_apply,Prod.snd_sub,Prod.smul_snd,smul_eq_mul,mul_div_cancel₀ _ hp.ne']

theorem forceError_apply (t : ℝ) (ξ : Space d) (x : ℝ) :
    M.forceError t ξ (0,x) = M.identify t ξ (0,x) - M.m⁻¹ • rot (-(M.m*t)) (0,x) := by
  have he : M.prepare t ξ (0,x) = (M.rootProduct t ξ)⁻¹ • ((0,x) : Plane) := by
    rw [M.prepare_apply]
    simp [div_eq_inv_mul]
  rw [forceError,sub_apply,smul_apply,smul_apply,identify,
    ContinuousLinearMap.comp_apply,he,map_smul]

end FLRW.Model
