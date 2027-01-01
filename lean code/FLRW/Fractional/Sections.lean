import FLRW.Fractional.Dilation

/-! Sections of the nonnegative function in the proof of eq:diff. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d : ℕ} {ρ : ℝ}

def stepDiff (i : Fin d) (u : CField d) (z : ℝ) : CField d := move (z • axis i) u - u

def diffForm (ρ : ℝ) (i : Fin d) (u : CField d) (z : ℝ) : ℝ :=
  diffWeight ρ z * ‖stepDiff i u z‖^2

def dirDensity (s : ℝ) (i : Fin d) (u : CField d) (ξ : Space d) : ℝ :=
  |ξ i| ^ (2*s) * ‖FT u ξ‖^2

def diffJoint (ρ : ℝ) (i : Fin d) (u : CField d) (z : ℝ) (ξ : Space d) :=
  diffKernel ρ (ξ i) z * ‖FT u ξ‖^2

theorem stepDiff_ft (i : Fin d) (u : CField d) (z : ℝ) :
    (FT (stepDiff i u z) : Space d → ℂ) =ᵐ[volume] fun ξ => (phasor (z*ξ i)-1) * FT u ξ := by
  rw [stepDiff,map_sub]
  filter_upwards [Lp.coeFn_sub (FT (move (z • axis i) u)) (FT u),
    move_ft (z • axis i) u] with ξ hx hy
  rw [hx,Pi.sub_apply,hy]
  simp only [inner_smul_right,axis,EuclideanSpace.inner_single_right,conj_trivial,one_mul,sub_mul]

theorem diffForm_eq (ρ : ℝ) (i : Fin d) (u : CField d) (z : ℝ) :
    diffForm ρ i u z = ‖stepDiff i u z‖^2 / |z|^(1+2*ρ) := by
  rw [diffForm,diffWeight_eq,div_eq_inv_mul]

theorem diffForm_nonneg (ρ : ℝ) (i : Fin d) (u : CField d) (z : ℝ) :
    0 ≤ diffForm ρ i u z := mul_nonneg (diffWeight_nonneg _ _) (sq_nonneg _)

theorem diffJoint_nonneg (ρ : ℝ) (i : Fin d) (u : CField d) (z : ℝ) (ξ : Space d) :
    0 ≤ diffJoint ρ i u z ξ := mul_nonneg (diffKernel_nonneg _ _ _) (sq_nonneg _)

theorem diffJoint_meas (ρ : ℝ) (i : Fin d) (u : CField d) :
    AEStronglyMeasurable (Function.uncurry (diffJoint ρ i u)) (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × Space d => phasor (p.1 * p.2 i) - 1) :=
    (phasor_cont.comp (continuous_fst.mul
      ((PiLp.continuous_apply _ _ i).comp continuous_snd))).sub continuous_const
  have ha : AEStronglyMeasurable (fun p : ℝ × Space d => FT u p.2) (volume.prod volume) :=
    (Lp.aestronglyMeasurable _).comp_snd
  exact (((diffWeight_meas ρ).comp measurable_fst).aestronglyMeasurable.mul
    ((hc.norm.pow 2).aestronglyMeasurable)).mul (ha.norm.pow 2)

theorem diffJoint_spatial (ρ : ℝ) (i : Fin d) (u : CField d) (z : ℝ) :
    Integrable (diffJoint ρ i u z) ∧
      (∫ ξ, diffJoint ρ i u z ξ) = diffForm ρ i u z := by
  have he : (diffJoint ρ i u z) =ᵐ[volume] fun ξ =>
      diffWeight ρ z * ‖FT (stepDiff i u z) ξ‖^2 := by
    filter_upwards [stepDiff_ft i u z] with ξ hx
    rw [diffJoint,diffKernel,hx,norm_mul,mul_pow,mul_assoc]
  refine ⟨((lp_sq_integrable _).const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,← lp_two_sq,FT.norm_map]
  rfl

theorem diffJoint_scalar (hp : 0 < ρ) (hq : ρ < 1) (i : Fin d) (u : CField d)
    (ξ : Space d) :
    Integrable (fun z => diffJoint ρ i u z ξ) ∧
      (∫ z, diffJoint ρ i u z ξ) = diffConst ρ * dirDensity ρ i u ξ := by
  refine ⟨(diffKernel_integrable hp hq _).mul_const _,?_⟩
  unfold diffJoint dirDensity
  rw [integral_mul_const,diffKernel_integral hp,mul_assoc]

end FLRW
