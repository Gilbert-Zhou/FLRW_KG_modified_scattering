import FLRW.Linear.NormalSystem
import FLRW.Linear.RootScale

/-! The actual displacement and velocity, their inverse, and the homogeneous equation. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Model

variable {d : ℕ} (M : Model d) {t : ℝ}

def stiffness (t : ℝ) (ξ : Space d) : ℝ := M.omega t ξ ^ 2 + M.q * (T t)⁻¹ ^ 2

def recover (t : ℝ) (ξ : Space d) : Mat₂ :=
  let pos := (M.rootRatio t ξ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ
  pos.prod (M.rootProduct t ξ • ContinuousLinearMap.snd ℝ ℝ ℝ - M.shift t ξ • pos)

def prepare (t : ℝ) (ξ : Space d) : Mat₂ :=
  (M.rootRatio t ξ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((M.rootProduct t ξ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ +
      M.shift t ξ • ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem recover_apply (t : ℝ) (ξ : Space d) (x : Plane) :
    M.recover t ξ x =
      (x.1 / M.rootRatio t ξ, M.rootProduct t ξ * x.2 - M.shift t ξ * (x.1 / M.rootRatio t ξ)) := by
  ext <;> simp [recover,div_eq_inv_mul]

theorem prepare_apply (t : ℝ) (ξ : Space d) (x : Plane) :
    M.prepare t ξ x = (M.rootRatio t ξ * x.1, (x.2 + M.shift t ξ * x.1) / M.rootProduct t ξ) := by
  ext <;> simp [prepare,div_eq_inv_mul,mul_add]

theorem recover_prepare (ht : 0 ≤ t) (ξ : Space d) (x : Plane) :
    M.recover t ξ (M.prepare t ξ x) = x := by
  rw [M.recover_apply,M.prepare_apply]
  simp only [mul_div_cancel_left₀ _ (M.rootRatio_pos ht ξ).ne',
    mul_div_cancel₀ _ (M.rootProduct_pos ht ξ).ne',add_sub_cancel_right]

theorem prepare_recover (ht : 0 ≤ t) (ξ : Space d) (x : Plane) :
    M.prepare t ξ (M.recover t ξ x) = x := by
  rw [M.prepare_apply,M.recover_apply]
  simp only [mul_div_cancel_left₀ _ (M.rootProduct_pos ht ξ).ne',
    mul_div_cancel₀ _ (M.rootRatio_pos ht ξ).ne',sub_add_cancel]

def evolve (t : ℝ) (ξ : Space d) : Mat₂ :=
  (M.recover t ξ).comp (M.normal t ξ)

def identify (t : ℝ) (ξ : Space d) : Mat₂ :=
  (M.terminal t ξ).comp (M.prepare t ξ)

theorem identify_evolve (ht : 0 ≤ t) (ξ : Space d) (b : Plane) :
    M.identify t ξ (M.evolve t ξ b) = b := by
  simp only [identify,evolve,ContinuousLinearMap.comp_apply,M.prepare_recover ht,M.terminal_normal ht]

theorem evolve_identify (ht : 0 ≤ t) (ξ : Space d) (x : Plane) :
    M.evolve t ξ (M.identify t ξ x) = x := by
  simp only [identify,evolve,ContinuousLinearMap.comp_apply,M.normal_terminal ht,M.recover_prepare ht]

theorem evolve_fst (t : ℝ) (ξ : Space d) (b : Plane) :
    (M.evolve t ξ b).1 = (M.normal t ξ b).1 / M.rootRatio t ξ := by
  simp only [evolve,ContinuousLinearMap.comp_apply,M.recover_apply]

theorem evolve_snd (t : ℝ) (ξ : Space d) (b : Plane) :
    (M.evolve t ξ b).2 = M.rootProduct t ξ * (M.normal t ξ b).2 -
      M.shift t ξ * (M.evolve t ξ b).1 := by
  simp only [evolve,ContinuousLinearMap.comp_apply,M.recover_apply]

theorem evolve_fst_deriv (ht : 0 ≤ t) (ξ : Space d) (b : Plane) :
    HasDerivWithinAt (fun y => (M.evolve y ξ b).1) (M.evolve t ξ b).2 forwardTime t := by
  have h1 : HasDerivWithinAt (fun y => (M.normal y ξ b).1)
      (M.omega t ξ * (M.normal t ξ b).2) forwardTime t := (M.normal_deriv ht ξ b).fst
  have h := h1.div (M.rootRatio_deriv ht ξ).hasDerivWithinAt
    (M.rootRatio_pos ht ξ).ne'
  rw [M.evolve_snd]
  simp only [M.evolve_fst]
  convert h using 1
  rw [← M.root_mul ht ξ]
  have hp := M.rootRatio_pos ht ξ
  field_simp

theorem evolve_snd_deriv (ht : 0 ≤ t) (ξ : Space d) (b : Plane) :
    HasDerivWithinAt (fun y => (M.evolve y ξ b).2)
      (-M.stiffness t ξ * (M.evolve t ξ b).1) forwardTime t := by
  have h := ((M.rootProduct_deriv ht ξ).hasDerivWithinAt.mul
    (M.normal_deriv ht ξ b).snd).sub
    ((M.shift_deriv ht ξ).hasDerivWithinAt.mul (M.evolve_fst_deriv ht ξ b))
  simp only [M.evolve_snd] at h ⊢
  convert h using 1
  simp only [M.evolve_fst,stiffness,rem]
  rw [← M.root_mul ht ξ]
  have hp := M.rootRatio_pos ht ξ
  have hd := M.rootProduct_pos ht ξ
  field_simp
  ring

theorem evolve_deriv (ht : 0 ≤ t) (ξ : Space d) (b : Plane) :
    HasDerivWithinAt (fun y => M.evolve y ξ b)
      ((M.evolve t ξ b).2, -M.stiffness t ξ * (M.evolve t ξ b).1) forwardTime t :=
  (M.evolve_fst_deriv ht ξ b).prodMk (M.evolve_snd_deriv ht ξ b)

end FLRW.Model
