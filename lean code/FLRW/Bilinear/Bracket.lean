import FLRW.Bilinear.Transfer
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace FLRW.Bilinear
open Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d}
  {x : Space d} {z S ρ e K A B D I L a p : ℝ} {v w j k : ℂ}
  {T : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ}

/-- The squared Fourier integrand of the inhomogeneous one-direction norm. -/
def directional (ρ : ℝ) (i : Fin d) (u : CField d) (ξ : Space d) :=
  ‖(Real.sqrt (1+(ξ i)^2))^ρ • FT u ξ‖^2

lemma directional_eq (ρ : ℝ) (i : Fin d) (u : CField d) (ξ : Space d) :
    directional ρ i u ξ = (1+(ξ i)^2)^ρ * ‖FT u ξ‖^2 := by
  rw [directional,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    ← rpow_mul_natCast (sqrt_nonneg _),mul_comm ρ,rpow_natCast_mul (sqrt_nonneg _),
    sq_sqrt (by positivity)]

lemma directional_le (hr : ρ ∈ Icc (0:ℝ) 1) (i : Fin d) (u : CField d) (ξ : Space d) :
    directional ρ i u ξ ≤ ‖FT u ξ‖^2 + dirDensity ρ i u ξ := by
  have he := rpow_add_le_add_rpow zero_le_one (sq_nonneg |ξ i|) hr.1 hr.2
  rw [one_rpow,← rpow_natCast_mul (abs_nonneg _),Nat.cast_ofNat,sq_abs] at he
  rw [directional_eq,dirDensity]
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right he (sq_nonneg ‖FT u ξ‖)

lemma directional_mass (hr : ρ ∈ Icc (0:ℝ) 1) (h : ‖u‖^2 ≤ A) (hi : Mass (dirDensity ρ i u) B) :
    Mass (directional ρ i u) (A+B) := by
  have hm : AEStronglyMeasurable (directional ρ i u) volume := by
    have hc := (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
    simp only [funext (directional_eq ρ i u)]
    exact (show Measurable (fun ξ : Space d => (1+(ξ i)^2)^ρ) by
      fun_prop).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)
  have hF := (lp_sq_integrable (FT u)).add hi.1
  have ht : Integrable (directional ρ i u) := by
    refine hF.mono' hm (.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ directional ρ i u ξ from sq_nonneg _)]
    exact directional_le hr _ _ _
  refine ⟨ht,(integral_mono ht hF (directional_le hr _ _)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (lp_sq_integrable _) hi.1,← lp_two_sq,FT.norm_map]
  exact add_le_add h hi.2

lemma directional_zero (i : Fin d) (u : CField d) :
    Mass (directional 0 i u) (‖u‖^2) := by
  have he : directional 0 i u = fun ξ => ‖FT u ξ‖^2 := by
    ext ξ
    rw [directional_eq,rpow_zero,one_mul]
  rw [he]
  exact ⟨lp_sq_integrable _,by rw [← lp_two_sq,FT.norm_map]⟩

end FLRW.Bilinear
