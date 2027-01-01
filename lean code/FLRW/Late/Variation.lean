import FLRW.Early.Comparison

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open FLRW.Taylor FLRW.Periodic
open Complex (I)
variable {z : ℂ} {v : CField d}

theorem phaseD_add (M : Model d) (t y : ℝ) (z : ℂ) :
    (M.phaseD t (phase M.κ M.k y z)).comp (M.phaseD y z) = M.phaseD (t+y) z := by
  have he : phase M.κ M.k t ∘ phase M.κ M.k y = phase M.κ M.k (t+y) :=
    funext (phase_add _ _ _ _)
  have hd := (M.phase_real_deriv t (phase M.κ M.k y z)).comp z (M.phase_real_deriv y z)
  rw [he] at hd
  exact hd.unique (M.phase_real_deriv _ _)

lemma phaseD_zero (M : Model d) (z : ℂ) : M.phaseD 0 z = (1 : Der) := by
  apply ContinuousLinearMap.ext
  intro v
  simp [phaseD,phasor]

def linearShear (M : Model d) (z : ℂ) : Der := (-I*(M.κ:ℂ)) • M.shear z

lemma phaseD_spin (M : Model d) (t : ℝ) (z : ℂ) :
    M.phaseD t z = (spin (M.slowAngle t z)).comp ((1 : Der) + t • M.linearShear z) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [phaseD,ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,add_apply,spin_apply,
    slowAngle,spinVelocity,linearShear,one_apply_eq_self,ContinuousLinearMap.id_apply,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [show t*(-M.κ*‖z‖^M.k) = -M.κ*t*‖z‖^M.k by ring]
  ring

lemma phaseD_joint (M : Model d) :
    Continuous (fun p : ℝ × ℂ => M.phaseD p.1 p.2) := by
  simp_rw [M.phaseD_spin]
  have hs : Continuous M.linearShear := M.shear_cont.const_smul (-I*(M.κ:ℂ))
  exact (spin_cont.comp M.slowAngle_cont).clm_comp
    (continuous_const.add (continuous_fst.smul (hs.comp continuous_snd)))

lemma phaseD_initial (M : Model d) (z : ℂ) :
    HasDerivAt (fun t => M.phaseD t z) (M.meanD z) 0 := by
  have ht := ((hasDerivAt_id' (0:ℝ)).smul_const (M.linearShear z)).const_add (1 : Der)
  rw [one_smul] at ht
  have h := (spin_deriv (M.slow_deriv 0 z)).clm_comp ht
  simp_rw [M.phaseD_spin]
  convert h using 1
  apply ContinuousLinearMap.ext
  intro w
  simp only [meanD,powerD,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,linearShear,spin_apply,slowAngle,zero_mul,
    spinVelocity,Complex.ofReal_mul,Complex.ofReal_neg,zero_smul,add_zero,
    one_apply_eq_self,Complex.real_smul,smul_eq_mul,phasor,Complex.ofReal_zero,Complex.exp_zero]
  ring

end FLRW.Model
