import FLRW.Flow.Power
import FLRW.Linear.Free
import FLRW.LongRange.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Scalar integrand common to the first-harmonic obstruction and to
the critical amplitude equation. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW

theorem phasor_add (a b : ℝ) : phasor (a+b) = phasor a * phasor b := by
  rw [phasor,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

@[simp] theorem phasor_norm (t : ℝ) : ‖phasor t‖ = 1 := by simp [phasor,Complex.norm_exp]
@[simp] theorem phasor_pi : phasor π = -1 := Complex.exp_pi_mul_I
@[simp] theorem phasor_two_pi : phasor (2*π) = 1 := by
  rw [two_mul,phasor_add,phasor_pi,neg_mul_neg,one_mul]

theorem phasor_cont : Continuous phasor := by unfold phasor; fun_prop
theorem phasor_periodic : Function.Periodic phasor (2*π) := fun x => by
  rw [phasor_add,phasor_two_pi,mul_one]

namespace Model
variable {d : ℕ} (M : Model d)

def polarPower (z : ℂ) := (‖z‖^M.k : ℝ) • z
def firstHarmonic (z : ℂ) (t : ℝ) := phasor (-t) * (M.N (phasor t * z).re : ℂ)
def quarterIntegral := ∫ t in (0:ℝ)..π/2, cos t ^ (M.p+1)

theorem polarPower_cont : Continuous M.polarPower :=
  (continuous_id.norm.rpow_const (fun _ => Or.inr M.k_pos.le)).smul continuous_id

theorem polarPower_norm (z : ℂ) : ‖M.polarPower z‖ = ‖z‖ ^ M.p := by
  rw [polarPower,norm_smul,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  conv_rhs => rw [show M.p = M.k+1 by unfold k; ring]
  rw [rpow_add_of_nonneg (norm_nonneg z) M.k_pos.le zero_le_one,rpow_one]

theorem polarPower_zero (z : ℂ) : M.polarPower z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero,M.polarPower_norm,Real.rpow_eq_zero (norm_nonneg _) M.p_pos.ne',norm_eq_zero]

theorem firstHarmonic_joint : Continuous (Function.uncurry M.firstHarmonic) := by
  have h : Continuous (fun p : ℂ × ℝ => M.N (phasor p.2 * p.1).re) :=
    M.N_cont.comp (Complex.continuous_re.comp ((phasor_cont.comp continuous_snd).mul
      (continuous_fst (X := ℂ) (Y := ℝ))))
  exact (phasor_cont.comp (continuous_snd (X := ℂ) (Y := ℝ)).neg).mul
    (Complex.continuous_ofReal.comp h)

theorem firstHarmonic_cont (z : ℂ) : Continuous (M.firstHarmonic z) :=
  by
    have h := M.firstHarmonic_joint.comp
      ((continuous_const (y := z)).prodMk (continuous_id (X := ℝ)))
    simpa only [Function.comp_def,Function.uncurry,Prod.mk.eta,id_eq] using h

theorem firstHarmonic_norm (z : ℂ) (t : ℝ) : ‖M.firstHarmonic z t‖ ≤ ‖z‖^M.p := by
  rw [firstHarmonic,norm_mul,phasor_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,M.abs_N]
  exact rpow_le_rpow (abs_nonneg _) ((Complex.abs_re_le_norm _).trans_eq
    (by rw [norm_mul,phasor_norm,one_mul])) M.p_pos.le

theorem firstHarmonic_pi (z : ℂ) : Function.Periodic (M.firstHarmonic z) π := by
  intro t
  simp only [firstHarmonic,phasor_add,phasor_pi,neg_add,phasor_neg,inv_neg,inv_one,
    mul_neg,neg_mul,mul_one,Complex.neg_re,N,abs_neg,Complex.ofReal_neg,neg_neg]

theorem firstHarmonic_shift (z : ℂ) (t : ℝ) :
    M.firstHarmonic z t = M.polarPower z * M.firstHarmonic 1 (t + z.arg) := by
  have hp : (‖z‖:ℂ) * phasor z.arg = z := Complex.norm_mul_exp_arg_mul_I z
  have hx : (phasor t * z).re = ‖z‖ * (phasor (t + z.arg)).re := by
    rw [← Complex.re_ofReal_mul,phasor_add,mul_left_comm, hp]
  have he : z * phasor (-(t + z.arg)) = (‖z‖:ℂ) * phasor (-t) := by
    rw [neg_add,phasor_add,phasor_neg z.arg,mul_left_comm]
    have hh : z * (phasor z.arg)⁻¹ = (‖z‖:ℂ) := by
      rw [← div_eq_mul_inv,div_eq_iff (by simp [phasor]),hp]
    rw [hh,mul_comm]
  rw [firstHarmonic,firstHarmonic,polarPower,Complex.real_smul,mul_one,hx,N,N,abs_mul,
    abs_of_nonneg (norm_nonneg _), Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]
  push_cast
  rw [mul_assoc _ z,← mul_assoc z,he]
  ring

end Model
end FLRW
