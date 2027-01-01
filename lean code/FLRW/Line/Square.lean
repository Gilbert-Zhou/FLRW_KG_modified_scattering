import FLRW.Line.First
import FLRW.Fractional.Bounds

/-! Pointwise directional square functions and their L² mass. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d : ℕ} {i : Fin d} {ρ : ℝ} {u : CField d} {f : Space d → ℂ}

def squareStep (ρ : ℝ) (i : Fin d) (f : Space d → ℂ) (x : Space d) (z : ℝ) :=
  diffWeight ρ z * ‖f (x+z • axis i)-f x‖^2

def squareTotal (ρ : ℝ) (i : Fin d) (f : Space d → ℂ) (x : Space d) :=
  ∫ z, squareStep ρ i f x z

theorem squareStep_nonneg (ρ : ℝ) (i : Fin d) (f : Space d → ℂ) (x : Space d) (z : ℝ) :
    0 ≤ squareStep ρ i f x z :=
  mul_nonneg (diffWeight_nonneg _ _) (sq_nonneg _)

theorem squareTotal_nonneg (ρ : ℝ) (i : Fin d) (f : Space d → ℂ) (x : Space d) :
    0 ≤ squareTotal ρ i f x := integral_nonneg (squareStep_nonneg _ _ _ _)

theorem Rep.stepDiff (hf : Rep u f) (i : Fin d) (z : ℝ) :
    (FLRW.stepDiff i u z : Space d → ℂ) =ᵐ[volume] fun x => f (x+z • axis i) - f x := by
  refine (Lp.coeFn_sub (move (z • axis i) u) u).trans ?_
  exact (move_rep _ hf.2).sub hf.2.symm

theorem Rep.step_integrable (hf : Rep u f) (ρ : ℝ) (i : Fin d) (z : ℝ) :
    Integrable (fun x => squareStep ρ i f x z) ∧
      (∫ x, squareStep ρ i f x z) = diffForm ρ i u z := by
  have he : (fun x => squareStep ρ i f x z) =ᵐ[volume] fun x =>
      diffWeight ρ z * ‖FLRW.stepDiff i u z x‖^2 := by
    filter_upwards [hf.stepDiff i z] with x hx
    rw [squareStep,hx]
  refine ⟨((lp_sq_integrable _).const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,← lp_two_sq]
  rfl

theorem Rep.square (hf : Rep u f) (hi : Integrable (diffForm ρ i u)) :
    (∀ᵐ x ∂volume, Integrable (squareStep ρ i f x)) ∧
      Integrable (squareTotal ρ i f) ∧
      (∫ x, squareTotal ρ i f x) = ∫ z, diffForm ρ i u z := by
  have hm : AEStronglyMeasurable (Function.uncurry (squareStep ρ i f)) (volume.prod volume) := by
    have hc : Continuous (fun p : Space d × ℝ => f (p.1+p.2 • axis i) - f p.1) :=
      (hf.1.comp (continuous_fst.add (continuous_snd.smul continuous_const))).sub
        (hf.1.comp continuous_fst)
    exact ((diffWeight_meas ρ).comp measurable_snd).aestronglyMeasurable.mul
      (hc.norm.pow 2).aestronglyMeasurable
  have hj : Integrable (Function.uncurry (squareStep ρ i f)) (volume.prod volume) := by
    apply (integrable_prod_iff' hm).mpr
    refine ⟨.of_forall fun z => (hf.step_integrable _ _ z).1,?_⟩
    refine hi.congr (.of_forall fun z => ?_)
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (squareStep_nonneg _ _ _ _ _)]
    exact (hf.step_integrable ρ i z).2.symm
  refine ⟨hj.prod_right_ae,hj.integral_prod_left,?_⟩
  unfold squareTotal
  rw [integral_integral_swap hj]
  exact integral_congr_ae (.of_forall fun z => (hf.step_integrable ρ i z).2)

end FLRW
