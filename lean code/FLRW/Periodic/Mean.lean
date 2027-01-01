import FLRW.Periodic.Joint
import FLRW.Periodic.Size

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}

namespace Model
open Periodic
variable (M : Model d)

def movingMean (y : ℝ) (z : ℂ) := M.meanD (phase M.κ M.k y z)

def movingMeanRate (y : ℝ) (z : ℂ) :=
  turnRate (M.slowAngle y z) (M.spinVelocity z) (M.meanD z)

lemma meanD_cont : Continuous M.meanD := M.powerD_cont.const_smul (-Complex.I * M.κ)

lemma movingMean_cont : Continuous (Function.uncurry M.movingMean) := by
  have h := M.meanD_cont.comp M.phase_joint_cont
  simp only [Function.comp_def] at h
  unfold Function.uncurry movingMean
  exact h

lemma movingMeanRate_cont : Continuous (Function.uncurry M.movingMeanRate) := by
  have hs := M.slowAngle_cont
  have hv := M.spinVelocity_cont.comp (continuous_snd (X := ℝ))
  have hk := M.meanD_cont.comp (continuous_snd (X := ℝ))
  unfold Function.uncurry movingMeanRate turnRate spinRate
  unfold Function.uncurry at hs
  have hp := spin_cont.comp hs
  have hm := spin_cont.comp hs.neg
  have h1 := ((Complex.continuous_ofReal.comp hv).mul (continuous_const (y := Complex.I))).smul hp
  have h2 := ((Complex.continuous_ofReal.comp hv.neg).mul (continuous_const (y := Complex.I))).smul hm
  exact (h1.clm_comp (hk.clm_comp hm)).add (hp.clm_comp (hk.clm_comp h2))

theorem movingMean_deriv (y : ℝ) (z : ℂ) :
    HasDerivAt (fun s => M.movingMean s z) (M.movingMeanRate y z) y := by
  have h := turn_deriv (M.slow_deriv y z) (hasDerivAt_const y (M.meanD z))
  have hz : turn (M.slowAngle y z) 0 = 0 := by
    apply norm_le_zero_iff.mp
    exact (turn_le _ _).trans_eq norm_zero
  rw [hz,zero_add] at h
  simp only [M.meanD_turn,M.slow_to_phase] at h
  exact h

lemma movingMean_le (y : ℝ) (z : ℂ) : ‖M.movingMean y z‖ ≤ M.bandMeanConst * ‖z‖^M.k := by
  simpa only [movingMean,norm_phase] using M.meanD_le (phase M.κ M.k y z)

lemma movingMeanRate_le (y : ℝ) (z : ℂ) : ‖M.movingMeanRate y z‖ ≤
    2*|M.κ| * M.bandMeanConst * (‖z‖^M.k)^2 := by
  refine ((turnRate_le _ _ _).trans (mul_le_mul_of_nonneg_left (M.meanD_le z)
    (by positivity))).trans_eq ?_
  rw [M.spinVelocity_abs]
  ring

end Model
end FLRW
