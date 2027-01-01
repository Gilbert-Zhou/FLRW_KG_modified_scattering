import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The two-sided map on a real Banach algebra. We bound its inverse
by contraction without commuting either factor through the unknown. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Sylvester
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  {A H D X : R} {c C t : ℝ}

def sumOp (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] : R →L[ℝ] R →L[ℝ] R :=
  ContinuousLinearMap.mul ℝ R + (ContinuousLinearMap.mul ℝ R).flip

lemma sum_apply (A X : R) : sumOp R A X = A*X + X*A := rfl

def scaled (C : ℝ) (A : R) := (2*C)⁻¹ • sumOp R A

lemma scaled_apply (C : ℝ) (A X : R) :
    scaled C A X = (2*C)⁻¹ • (A*X + X*A) := rfl

structure Gap (c C : ℝ) (A : R) : Prop where
  lower : 0 < c
  upper : 0 < C
  order : c ≤ C
  contract : ‖1-C⁻¹ • A‖ ≤ 1-c/C

lemma residual (C : ℝ) (A X : R) :
    (1 - scaled C A) X =
      (1/2:ℝ) • ((1-C⁻¹ • A)*X + X*(1-C⁻¹ • A)) := by
  change X - (2*C)⁻¹ • (A*X+X*A) = _
  rw [sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,mul_inv_rev]
  module

lemma Gap.norm_residual (h : Gap c C A) :
    ‖1 - scaled C A‖ ≤ 1 - c/C := by
  have hp := sub_nonneg.mpr ((div_le_one h.upper).mpr h.order)
  apply ContinuousLinearMap.opNorm_le_bound _ hp
  intro X
  let Z := 1-C⁻¹ • A
  have h1 := (norm_mul_le Z X).trans (mul_le_mul_of_nonneg_right h.contract (norm_nonneg _))
  have h2 := (norm_mul_le X Z).trans (mul_le_mul_of_nonneg_left h.contract (norm_nonneg _))
  rw [residual,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  ring

lemma Gap.strict (h : Gap c C A) : ‖1 - scaled C A‖ < 1 :=
  h.norm_residual.trans_lt (sub_lt_self _ (div_pos h.lower h.upper))

lemma Gap.control (h : Gap c C A) (X : R) :
    2*c * ‖X‖ ≤ ‖A*X + X*A‖ := by
  have hl := norm_sub_norm_le X (scaled C A X)
  have hr : ‖X - scaled C A X‖ ≤ (1-c/C)*‖X‖ :=
    (1-scaled C A).le_of_opNorm_le h.norm_residual X
  have hh := hl.trans hr
  have hc := h.upper
  rw [scaled_apply,norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (2*C)⁻¹)] at hh
  field_simp at hh
  linarith

end FLRW.Sylvester
