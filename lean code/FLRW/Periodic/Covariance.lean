import FLRW.Periodic.Spin

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}

namespace Model
open Periodic
variable (M : Model d)

lemma power_turn (s : ℝ) (z : ℂ) :
    turn s (M.powerD z) = M.powerD (spin s z) := by
  have he : spin s ∘ M.polarPower ∘ spin (-s) = M.polarPower := by
    funext w
    simp only [Function.comp_apply,polarPower,map_smul,spin_cancel]
    rw [spin_apply,norm_mul,phasor_norm,one_mul]
  have hd := (spin s).hasFDerivAt.comp (spin s z)
    ((M.polarPower_deriv (spin (-s) (spin s z))).comp (spin s z) (spin (-s)).hasFDerivAt)
  have hx : spin (-s) (spin s z) = z := by simpa using spin_cancel (-s) z
  rw [he,hx] at hd
  exact hd.unique (M.polarPower_deriv _)

def meanD (z : ℂ) : Der := (-Complex.I * M.κ) • M.powerD z

lemma meanD_turn (s : ℝ) (z : ℂ) :
    turn s (M.meanD z) = M.meanD (spin s z) := by
  rw [meanD,meanD,← M.power_turn s z]
  apply ContinuousLinearMap.ext
  intro w
  simp only [turn_apply,smul_apply,smul_eq_mul]
  ring

lemma forcingD_turn (s t : ℝ) (z : ℂ) :
    turn s (M.forcingD z (t+s)) = M.forcingD (spin s z) t := by
  have h1 (w : ℂ) : massObservation (t+s) (phasor (-s)*w) = massObservation t w := by
    rw [massObservation_apply,← mul_assoc,← phasor_add,add_neg_cancel_right,massObservation_apply]
  have h2 : massObservation (t+s) z = massObservation t (spin s z) := by
    rw [massObservation_apply,massObservation_apply,spin_apply,phasor_add,mul_assoc]
  have h3 : phasor s * phasor (-(t+s)) = phasor (-t) := by rw [← phasor_add]; congr 1; ring
  apply ContinuousLinearMap.ext
  intro w
  simp only [turn_apply,forcingD,smul_apply,ContinuousLinearMap.comp_apply,h1,h2,
    Complex.ofRealCLM_apply,smul_eq_mul]
  linear_combination (-Complex.I * M.lam / M.m) *
    (↑(M.p * |massObservation t (spin s z)|^M.k * massObservation t w) : ℂ) * h3

lemma oscD_turn (s t : ℝ) (z : ℂ) :
    turn s (M.oscillatoryD z (t+s)) = M.oscillatoryD (spin s z) t := by
  change turn _ (M.forcingD _ _-M.meanD _) = M.forcingD _ _-M.meanD _
  rw [turn_sub,M.forcingD_turn,M.meanD_turn]

end Model
end FLRW
