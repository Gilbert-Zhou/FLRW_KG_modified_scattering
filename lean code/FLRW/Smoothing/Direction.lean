import FLRW.Analysis.Difference
import FLRW.Taylor.Smooth

/-! Classical derivatives of representatives when two Fourier moments are integrable. -/
noncomputable section
open Real MeasureTheory Filter Set Topology PDE.Analysis.Fourier
namespace FLRW
variable {d : ℕ} {u : CField d} {G : Fin d → CField d}

lemma WeakGradient.dq_fourier (hg : WeakGradient u G) (i : Fin d) (h : ℝ) :
    ∀ᵐ ξ ∂volume, ‖FT (dq i h u) ξ‖ ≤ ‖FT (G i) ξ‖ := by
  filter_upwards [dq_ft i h u,hg.spec i] with ξ h1 h2
  rw [h1,h2]
  exact dq_ft_bound _ _ _ _

lemma WeakGradient.dq_rep (hg : WeakGradient u G) (i : Fin d)
    (hu : Integrable ((FT u) : Space d → ℂ))
    (hv : Integrable ((FT (G i)) : Space d → ℂ)) (h : ℝ) (x : Space d) :
    representative (dq i h u) x =
      h⁻¹ • (representative u (x + h • axis i) - representative u x) := by
  have hi := hv.mono (Lp.aestronglyMeasurable (FT (dq i h u))) (hg.dq_fourier i h)
  have hc := (representative_rep hu).1
  have hr : Rep (dq i h u)
      (fun y => h⁻¹ • (representative u (y+h • axis i)- representative u y)) :=
    ⟨by fun_prop,(FLRW.dq_rep i h (representative_ae hu)).symm⟩
  exact congrFun ((representative_rep hi).unique hr) x

lemma WeakGradient.dq_eval (hg : WeakGradient u G) (i : Fin d)
    (hv : Integrable ((FT (G i)) : Space d → ℂ)) (x : Space d) :
    Tendsto (fun h => representative (dq i h u) x) (𝓝[≠] 0)
      (𝓝 (representative (G i) x)) := by
  let f := fun (h : ℝ) (ξ : Space d) => phasor (inner ℝ ξ x) • (diffPhase h (ξ i) * FT u ξ)
  have ha (h : ℝ) : f h =ᵐ[volume] fun ξ => phasor (inner ℝ ξ x) • FT (dq i h u) ξ :=
    (dq_ft i h u).mono fun ξ hx => by simp only [f,hx]
  have ht : Tendsto (fun h => ∫ ξ, f h ξ) (𝓝[≠] 0)
      (𝓝 (∫ ξ, phasor (inner ℝ ξ x) • FT (G i) ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => ‖FT (G i) ξ‖) ?_ ?_ hv.norm ?_
    · refine .of_forall fun h => ?_
      have hi := hv.mono (Lp.aestronglyMeasurable (FT (dq i h u))) (hg.dq_fourier i h)
      exact (inverse_integrable hi x).1.congr (ha h).symm
    · refine .of_forall fun h => ?_
      filter_upwards [hg.dq_fourier i h,ha h] with ξ hx he
      rw [he,norm_smul,phasor_norm,one_mul]
      exact hx
    · filter_upwards [hg.spec i] with ξ he
      rw [he]
      exact tendsto_const_nhds.smul ((diffPhase_limit (ξ i)).mul_const _)
  refine (ht.const_smul (unitaryFourierFactor (Space d))).congr' (.of_forall fun h => ?_)
  rw [integral_congr_ae (ha h)]
  rfl

lemma WeakGradient.line (hg : WeakGradient u G) (i : Fin d)
    (hu : Integrable ((FT u) : Space d → ℂ))
    (hv : Integrable ((FT (G i)) : Space d → ℂ)) :
    LineDeriv i (representative u) (representative (G i)) := by
  intro x t
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine (hg.dq_eval i hv (x+t • axis i)).congr' (.of_forall fun h => ?_)
  simp only [hg.dq_rep i hu hv,add_smul,add_assoc]

end FLRW
