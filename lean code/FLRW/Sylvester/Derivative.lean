import FLRW.Sylvester.Inverse
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
open Real Set Filter Topology
namespace FLRW.Sylvester
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  {A H D X : R} {c C t : ℝ}
variable [CompleteSpace R] {a b : ℝ → R} {A' H' : R}

def solveRate (C : ℝ) (A A' H H' : R) : R :=
  solve C A (H' - (A'*solve C A H+solve C A H*A'))

theorem Gap.derivative (h : Gap c C (a t))
    (ha : HasDerivAt a A' t) (hb : HasDerivAt b H' t) :
    HasDerivAt (fun x => solve C (a x) (b x)) (solveRate C (a t) A' (b t) H') t := by
  let S := fun x => scaled C (a x)
  let F := fun x => solve C (a x) (b x)
  have hs : DifferentiableAt ℝ S t :=
    ((sumOp R).differentiableAt.comp t ha.differentiableAt).const_smul (2*C)⁻¹
  have hi := hs.inverse (scaled_unit h.strict)
  have hf : DifferentiableAt ℝ F t := hi.clm_apply (hb.differentiableAt.const_smul (2*C)⁻¹)
  have hc : ContinuousAt (fun y => ‖1-S y‖) t :=
    (continuousAt_const.sub hs.continuousAt).norm
  have hu : ∀ᶠ y in 𝓝 t, IsUnit (S y) := by
    filter_upwards [hc.eventually (gt_mem_nhds h.strict)] with y hy
    exact scaled_unit hy
  have he : b =ᶠ[𝓝 t] a*F + F*a := by
    filter_upwards [hu] with y hy
    exact (solve_eq h.upper hy (b y)).symm
  have hh : HasDerivAt (a*F+F*a)
      (A' * F t + a t * deriv F t + (deriv F t * a t + F t * A')) t :=
    (ha.mul hf.hasDerivAt).add (hf.hasDerivAt.mul ha)
  have hd := (hh.congr_of_eventuallyEq he).unique hb
  have hx : deriv F t = solveRate C (a t) A' (b t) H' := by
    apply h.unique
    rw [solveRate,h.eqn]
    change _ = H' - (A' * F t + F t * A')
    rw [← hd]
    abel
  rw [← hx]
  exact hf.hasDerivAt

lemma Gap.rate_norm (h : Gap c C A) (A' H H' : R) :
    ‖solveRate C A A' H H'‖ ≤ (2*c)⁻¹ * (‖H'‖ + 2*‖A'‖*‖solve C A H‖) := by
  refine (h.solve_norm _).trans (mul_le_mul_of_nonneg_left ?_
    (by have := h.lower; positivity))
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  exact ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans_eq
    (by ring)

end FLRW.Sylvester
