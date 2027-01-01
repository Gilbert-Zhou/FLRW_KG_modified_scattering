import FLRW.Sylvester.Gap

noncomputable section
open Real Set Filter Topology
namespace FLRW.Sylvester
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  {A H D X : R} {c C t : ℝ}

/-- Inversion is used only at the units certified by the residual estimate. -/
def solve (C : ℝ) (A H : R) : R :=
  Ring.inverse (scaled C A) ((2*C)⁻¹ • H)

lemma Gap.bound (h : Gap c C A) (he : A*D+D*A = H) : ‖D‖ ≤ (2*c)⁻¹ * ‖H‖ := by
  rw [inv_mul_eq_div,le_div_iff₀ (mul_pos (by norm_num) h.lower),mul_comm,← he]
  exact h.control D

lemma Gap.unique (h : Gap c C A) (he : A*D+D*A = A*X+X*A) : D = X := by
  have hs : A*(D-X)+(D-X)*A = 0 := by
    rw [mul_sub,sub_mul,show A*D - A*X + (D*A-X*A) = (A*D + D*A) - (A*X+X*A) by abel,
      he,sub_self]
  have hb := h.bound hs
  rw [norm_zero,mul_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)

variable [CompleteSpace R]

lemma scaled_unit (h : ‖1 - scaled C A‖ < 1) : IsUnit (scaled C A) := by
  have hh := IsUnit.one_sub_of_norm_lt_one h
  rwa [sub_sub_cancel] at hh

lemma solve_eq (hc : 0 < C) (hu : IsUnit (scaled C A)) (H : R) :
    A * solve C A H + solve C A H * A = H := by
  have h : scaled C A (solve C A H) = (2*C)⁻¹ • H := by
    change (scaled C A * Ring.inverse (scaled C A)) _ = _
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  rw [scaled_apply] at h
  exact smul_right_injective R (by positivity : (2*C)⁻¹ ≠ 0) h

lemma Gap.eqn (h : Gap c C A) (H : R) :
    A * solve C A H + solve C A H * A = H :=
  solve_eq h.upper (scaled_unit h.strict) H

lemma Gap.solve_norm (h : Gap c C A) (H : R) :
    ‖solve C A H‖ ≤ (2*c)⁻¹ * ‖H‖ := h.bound (h.eqn H)

lemma Gap.solve_anti (h : Gap c C A) {J : R} (ha : A*J = J*A)
    (hh : H*J = -(J*H)) : solve C A H * J = -(J * solve C A H) := by
  let X := solve C A H
  have he : A*X+X*A = H := h.eqn H
  apply h.unique
  change A*(X*J)+(X*J)*A = A*(-(J*X))+(-(J*X))*A
  calc
    _ = (A*X+X*A)*J := by rw [add_mul,mul_assoc,mul_assoc,mul_assoc,ha]
    _ = -(J*(A*X+X*A)) := by rw [he,hh]
    _ = _ := by rw [mul_neg,neg_mul,← neg_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,ha]

end FLRW.Sylvester
