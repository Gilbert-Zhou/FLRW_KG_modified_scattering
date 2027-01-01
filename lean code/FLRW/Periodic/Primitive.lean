import FLRW.Periodic.Covariance
import FLRW.Periodic.Turn

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}

namespace Model
open Periodic
variable (M : Model d)


def spinVelocity (z : ℂ) := -M.κ * ‖z‖^M.k
def slowAngle (y : ℝ) (z : ℂ) := y * M.spinVelocity z

lemma slow_to_phase (t : ℝ) (z : ℂ) :
    spin (M.slowAngle t z) z = phase M.κ M.k t z := by
  rw [slowAngle,spinVelocity,spin_apply,phase,mul_comm z,← mul_assoc,mul_comm t]
  rfl

lemma slow_deriv (t : ℝ) (z : ℂ) :
    HasDerivAt (fun y => M.slowAngle y z) (M.spinVelocity z) t := by
  have hh := (hasDerivAt_id' t).mul_const (M.spinVelocity z)
  rw [one_mul] at hh
  exact hh

lemma KD_deriv (z : ℂ) (t : ℝ) : HasDerivAt (M.KD z) (M.oscillatoryD z t) t :=
  intervalIntegral.integral_hasDerivAt_right ((M.oscillatoryD_time_cont z).intervalIntegrable 0 t)
    (M.oscillatoryD_time_cont z).stronglyMeasurable.stronglyMeasurableAtFilter
    (M.oscillatoryD_time_cont z).continuousAt

def K₂ (φ y : ℝ) (z : ℂ) : Der :=
  turn (M.slowAngle y z) (M.KD z (φ+M.slowAngle y z))

def fastD (φ y : ℝ) (z : ℂ) : Der := M.oscillatoryD (phase M.κ M.k y z) φ

def slowD (φ y : ℝ) (z : ℂ) : Der :=
  M.spinVelocity z • M.fastD φ y z +
    turnRate (M.slowAngle y z) (M.spinVelocity z) (M.KD z (φ+M.slowAngle y z))

lemma K₂_periodic (y : ℝ) (z : ℂ) : Function.Periodic (fun φ => M.K₂ φ y z) (2*π) := by
  intro t
  dsimp only [K₂]
  rw [add_right_comm t (2*π),M.KD_periodic]

lemma K₂_deriv {u : ℝ → ℝ} (h : HasDerivAt u A t) (z : ℂ) :
    HasDerivAt (fun y => M.K₂ (u y) y z)
      (A • M.fastD (u t) t z + M.slowD (u t) t z) t := by
  have hd := M.slow_deriv t z
  have he := (M.KD_deriv z (u t+M.slowAngle t z)).scomp t (h.add hd)
  have hh := turn_deriv hd he
  have ha (a b : ℝ) (x : Der) : (a+b) • x = a • x + b • x := by
    apply ContinuousLinearMap.ext
    intro w
    change (a+b) • x w = a • x w + b • x w
    rw [Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.ofReal_add,add_mul]
  simp only [Function.comp_def,Pi.add_apply] at hh
  erw [turn_smul,M.oscD_turn,M.slow_to_phase,ha,add_assoc] at hh
  exact hh

lemma K₂_slow (φ t : ℝ) (z : ℂ) :
    HasDerivAt (fun y => M.K₂ φ y z) (M.slowD φ t z) t := by
  have h := M.K₂_deriv (hasDerivAt_const t φ) z
  have hz (x : Der) : (0:ℝ) • x = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    change (0:ℝ) • x w = 0
    rw [Complex.real_smul,Complex.ofReal_zero,zero_mul]
  rw [hz,zero_add] at h
  exact h

lemma K₂_fast (φ t : ℝ) (z : ℂ) :
    HasDerivAt (fun x => M.K₂ x t z) (M.fastD φ t z) φ := by
  let s := M.slowAngle t z
  have he := (M.KD_deriv z (φ+s)).scomp φ ((hasDerivAt_id' φ).add_const s)
  have hh := turn_deriv (hasDerivAt_const φ s) he
  have hz (D : Der) : turnRate s 0 D = 0 := by
    apply norm_le_zero_iff.mp
    exact (turnRate_le _ _ _).trans_eq (by rw [abs_zero,mul_zero,zero_mul])
  rw [hz,add_zero,turn_smul,one_smul,M.oscD_turn,M.slow_to_phase] at hh
  exact hh

end Model
end FLRW
