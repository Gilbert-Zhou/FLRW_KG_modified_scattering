import FLRW.Linear.Fundamental
import FLRW.Linear.Plane

/-! The real rotated system, including the frequency-uniform terminal fundamental matrix. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
open Plane Volterra

variable {d : ℕ} (M : Model d) {t : ℝ}

def coeff (z : ℝ × Space d) : Mat₂ :=
  (rot (-M.linearPhase z.1 z.2)).comp
    ((shear (M.rem z.1 z.2)).comp (rot (M.linearPhase z.1 z.2)))

def coeffBound : ℝ := 4 * M.remConstant

theorem coeff_controlled : Controlled M.coeff M.coeffBound where
  nonneg := mul_nonneg (by norm_num) M.remConstant_pos.le
  continuous := by
    have hr : ContinuousOn (fun z : ℝ × Space d => M.rem z.1 z.2) (halfStrip (Space d)) :=
      fun z hz => (M.rem_continuousAt hz z.2).continuousWithinAt
    exact (rot_continuous.comp_continuousOn M.linearPhase_continuous.neg).clm_comp
      ((shear_continuous.comp_continuousOn hr).clm_comp
        (rot_continuous.comp_continuousOn M.linearPhase_continuous))
  bound y hy ξ := by
    let θ := M.linearPhase y ξ
    let r := M.rem y ξ
    calc
      _ ≤ ‖rot (-θ)‖ * ‖(shear r).comp (rot θ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * (‖shear r‖ * ‖rot θ‖) := mul_le_mul (norm_rot _)
        (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by norm_num)
      _ ≤ 2 * (M.remConstant * (T y)⁻¹ ^ 2 * 2) := by
        gcongr
        · exact mul_nonneg M.remConstant_pos.le (sq_nonneg _)
        · exact (norm_shear r).trans (M.rem_bound hy ξ)
        · exact norm_rot _
      _ = _ := by unfold coeffBound; ring

@[simp] theorem coeff_neg (s : ℝ) (ξ : Space d) : M.coeff (s,-ξ) = M.coeff (s,ξ) := by
  simp [coeff]

theorem J_neg (ht : 0 ≤ t) (ξ : Space d) : J M.coeff (t,-ξ) = J M.coeff (t,ξ) :=
  J_eq_of_eq (fun y _ => M.coeff_neg y ξ) ht

theorem K_neg (ht : 0 ≤ t) (ξ : Space d) : K M.coeff (t,-ξ) = K M.coeff (t,ξ) :=
  K_eq_of_eq (fun y _ => M.coeff_neg y ξ) ht

def normal (t : ℝ) (ξ : Space d) : Mat₂ := (rot (M.linearPhase t ξ)).comp (J M.coeff (t,ξ))

def terminal (t : ℝ) (ξ : Space d) : Mat₂ := (K M.coeff (t,ξ)).comp (rot (-M.linearPhase t ξ))

theorem terminal_normal (ht : 0 ≤ t) (ξ : Space d) (b : Plane) :
    M.terminal t ξ (M.normal t ξ b) = b := by
  simp only [normal,terminal,ContinuousLinearMap.comp_apply,rot_neg_rot,M.coeff_controlled.K_J ht]

theorem normal_terminal (ht : 0 ≤ t) (ξ : Space d) (b : Plane) :
    M.normal t ξ (M.terminal t ξ b) = b := by
  simp only [normal,terminal,ContinuousLinearMap.comp_apply,M.coeff_controlled.J_K ht,rot_rot_neg]

theorem normal_continuous :
    ContinuousOn (fun z : ℝ × Space d => M.normal z.1 z.2) (halfStrip (Space d)) :=
  (rot_continuous.comp_continuousOn M.linearPhase_continuous).clm_comp
    M.coeff_controlled.J_continuous

theorem terminal_continuous :
    ContinuousOn (fun z : ℝ × Space d => M.terminal z.1 z.2) (halfStrip (Space d)) :=
  M.coeff_controlled.K_continuous.clm_comp
    (rot_continuous.comp_continuousOn M.linearPhase_continuous.neg)

theorem normal_neg (ht : 0 ≤ t) (ξ : Space d) : M.normal t (-ξ) = M.normal t ξ := by
  simp [normal,M.J_neg ht]

theorem terminal_neg (ht : 0 ≤ t) (ξ : Space d) : M.terminal t (-ξ) = M.terminal t ξ := by
  simp [terminal,M.K_neg ht]

theorem normal_deriv (ht : 0 ≤ t) (ξ : Space d) (b : Plane) :
    HasDerivWithinAt (fun y => M.normal y ξ b)
      (M.omega t ξ * (M.normal t ξ b).2,
        (M.rem t ξ - M.omega t ξ) * (M.normal t ξ b).1) forwardTime t := by
  have h := rot_deriv (M.linearPhase_deriv ht ξ) (M.coeff_controlled.J_apply_deriv ht ξ b)
  unfold normal
  simp only [coeff,ContinuousLinearMap.comp_apply,rot_rot_neg,turn_apply,shear_apply] at h ⊢
  convert h using 1
  ext <;> simp <;> ring

theorem normal_limit (ξ : Space d) (b : Plane) :
    Tendsto (fun y => rot (-M.linearPhase y ξ) (M.normal y ξ b)) atTop (𝓝 b) := by
  simp only [normal,ContinuousLinearMap.comp_apply,rot_neg_rot]
  exact limit_clm (M.coeff_controlled.J_limit ξ) tendsto_const_nhds

end FLRW.Model
