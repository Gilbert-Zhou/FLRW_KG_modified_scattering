import FLRW.LongRange.Probe

/-! Quantitative continuity of the tested nonlinearity on bounded L^q balls.
All integrals use the canonical L² representatives. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Probe
variable {d : ℕ} (ψ : Probe d) (M : Model d) {u v : RField d} {ε C : ℝ}

def nonlinFactor (C : ℝ) : ℝ :=
  M.testFactor * ((∫ x, |ψ.val x|) + ψ.bound * C ^ M.testExponent + ψ.bound)

theorem nonlinear_difference (hv : QBound M.testExponent v C)
    (hd : QBound M.testExponent (u-v) ε) (he : 0 < ε) (he' : ε ≤ 1) :
    |ψ.nonlinear M u - ψ.nonlinear M v| ≤ ψ.nonlinFactor M C * ε := by
  have hu := hd.add hv (one_le_two.trans M.testExponent_two)
  rw [sub_add_cancel] at hu
  have h₁ := hv.integral M.testExponent_pos
  have h₂ := hd.integral M.testExponent_pos
  simp only [Real.norm_eq_abs] at h₁ h₂
  have ha := ψ.bound_nonneg
  have hb := M.testFactor_pos
  have heq := Real.rpow_pos_of_pos he M.testExponent
  have hi := (ψ.abs_integrable.add (h₁.1.const_mul ψ.bound)).add
    ((h₂.1.div_const (ε ^ M.testExponent)).const_mul ψ.bound)
  rw [nonlinear,nonlinear,← integral_sub (ψ.nonlinear_integrable M hu)
    (ψ.nonlinear_integrable M hv),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (M.testFactor * ε)) ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub u v] with x hx
    simp only [Real.norm_eq_abs,Pi.add_apply,Pi.sub_apply,hx,← mul_sub,abs_mul]
    refine (mul_le_mul_of_nonneg_left
      (M.N_difference M.testExponent_p he he' (u x) (v x)) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_add,mul_add,mul_one]
    exact add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ψ.abs_le x) (by positivity)))
      (mul_le_mul_of_nonneg_right (ψ.abs_le x) (by positivity))
  · rw [integral_const_mul,integral_add' (ψ.abs_integrable.add (h₁.1.const_mul ψ.bound))
        ((h₂.1.div_const _).const_mul ψ.bound),
      integral_add' ψ.abs_integrable (h₁.1.const_mul ψ.bound),
      integral_const_mul,integral_const_mul,integral_div,nonlinFactor,mul_right_comm M.testFactor _ ε]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁.2 ha))
      (mul_le_of_le_one_right ha ((div_le_one heq).mpr h₂.2))

end FLRW.Probe
