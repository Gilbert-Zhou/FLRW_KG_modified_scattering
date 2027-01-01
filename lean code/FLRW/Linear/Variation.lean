import FLRW.Linear.Oscillator

/-! Normal form for an arbitrary forced scalar trajectory and variation of constants. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
open Plane Volterra
variable {d : ℕ} (M : Model d) {t : ℝ}

def drift (t : ℝ) (ξ : Space d) (x : Plane) : Plane :=
  M.omega t ξ • turn x + shear (M.rem t ξ) x

theorem prepare_deriv (ht : 0 ≤ t) (ξ : Space d) (f : ℝ) (u : ℝ → Plane)
    (hu : HasDerivWithinAt u ((u t).2,-M.stiffness t ξ * (u t).1 + f) forwardTime t) :
    HasDerivWithinAt (fun y => M.prepare y ξ (u y))
      (M.drift t ξ (M.prepare t ξ (u t)) + M.prepare t ξ (0,f)) forwardTime t := by
  have h₁ : HasDerivWithinAt (fun y => (u y).1) (u t).2 forwardTime t := hu.fst
  have h₂ : HasDerivWithinAt (fun y => (u y).2)
      (-M.stiffness t ξ * (u t).1 + f) forwardTime t := hu.snd
  have hx := (M.rootRatio_deriv ht ξ).hasDerivWithinAt.mul h₁
  have hy := (h₂.add ((M.shift_deriv ht ξ).hasDerivWithinAt.mul h₁)).div
    (M.rootProduct_deriv ht ξ).hasDerivWithinAt (M.rootProduct_pos ht ξ).ne'
  simp only [M.prepare_apply]
  convert hx.prodMk hy using 1
  have hp := M.rootRatio_pos ht ξ
  have hd := M.rootProduct_pos ht ξ
  ext <;> simp [drift,stiffness,rem,← M.root_mul ht ξ] <;> field_simp <;> ring

theorem rot_turn (θ : ℝ) (x : Plane) : rot θ (turn x) = turn (rot θ x) := by
  ext <;> simp [rot_apply] <;> ring

theorem rotated_deriv (ht : 0 ≤ t) (ξ : Space d) (u : ℝ → Plane) (z : Plane)
    (hu : HasDerivWithinAt u (M.drift t ξ (u t) + z) forwardTime t) :
    HasDerivWithinAt (fun y => rot (-M.linearPhase y ξ) (u y))
      (M.coeff (t,ξ) (rot (-M.linearPhase t ξ) (u t)) +
        rot (-M.linearPhase t ξ) z) forwardTime t := by
  have h := rot_deriv (M.linearPhase_deriv ht ξ).neg hu
  convert h using 1
  simp only [coeff,ContinuousLinearMap.comp_apply,rot_rot_neg,drift,
    map_add,map_smul,rot_turn,neg_smul]
  abel

theorem identify_deriv (ht : 0 ≤ t) (ξ : Space d) (f : ℝ) (u : ℝ → Plane)
    (hu : HasDerivWithinAt u ((u t).2,-M.stiffness t ξ * (u t).1 + f) forwardTime t) :
    HasDerivWithinAt (fun y => M.identify y ξ (u y))
      (M.identify t ξ (0,f)) forwardTime t := by
  have h := M.rotated_deriv ht ξ _ _ (M.prepare_deriv ht ξ f u hu)
  have hk := (M.coeff_controlled.K_deriv ht ξ).clm_apply h
  simpa only [identify,terminal,ContinuousLinearMap.comp_apply,neg_apply,map_add,
    neg_add_cancel_left] using hk

theorem homogeneous_eq (ξ : Space d) (u : ℝ → Plane)
    (hu : ∀ y ≥ (0:ℝ), HasDerivWithinAt u ((u y).2,-M.stiffness y ξ * (u y).1)
      forwardTime y) (ht : 0 ≤ t) {s : ℝ} (hs : 0 ≤ s) :
    u t = M.evolve t ξ (M.identify s ξ (u s)) := by
  have hd : ∀ y ≥ (0:ℝ), HasDerivWithinAt (fun z => M.identify z ξ (u z)) 0 (Ici 0) y := by
    intro y hy
    have h := M.identify_deriv hy ξ 0 u (by simpa only [add_zero] using hu y hy)
    simpa only [show ((0,0) : Plane) = 0 from rfl,map_zero] using h
  rw [show M.identify s ξ (u s) = M.identify t ξ (u t) from const_of_zero hd hs ht,
    M.evolve_identify ht]

end FLRW.Model
