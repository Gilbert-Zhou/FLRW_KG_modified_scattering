import FLRW.Smoothing.Ball
import FLRW.Analysis.Multiplier

/-! The multiplier of any average of translations.
Duality through L² avoids pointwise evaluation of a Bochner integral. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Smoothing
variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {F : Space d → Space d} {m : Space d → ℂ}

theorem orb_integrable (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (h : Continuous F) (u : CField d) :
    Integrable (fun x => move (F x) u) μ :=
  (integrable_const ‖u‖).mono' ((move_continuous u).comp h).aestronglyMeasurable
    (.of_forall fun x => ((move (F x)).norm_map u).le)

theorem mean_swap (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (h : Continuous F) (g v : CField d) :
    (∫ x, ∫ ξ, phasor (inner ℝ ξ (F x)) * inner ℂ (g ξ) (v ξ) ∂volume ∂μ) =
       ∫ ξ, (∫ x, phasor (inner ℝ ξ (F x)) ∂μ) * inner ℂ (g ξ) (v ξ) := by
  let f (x ξ : Space d) := phasor (inner ℝ ξ (F x)) * inner ℂ (g ξ) (v ξ)
  have hi := (L2.integrable_inner (𝕜 := ℂ) g v).comp_snd μ
  have hp : Continuous (fun z : Space d × Space d => phasor (inner ℝ z.2 (F z.1))) :=
    phasor_cont.comp (continuous_snd.inner (h.comp continuous_fst))
  have ht : Integrable (Function.uncurry f) (μ.prod volume) := by
    refine hi.norm.mono' (hp.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [Function.uncurry,f,norm_mul,phasor_norm,one_mul,le_refl]
  rw [integral_integral_swap (f := f) ht]
  exact integral_congr_ae (.of_forall fun ξ => integral_mul_const _ _)

theorem mean_ft (h : Continuous F) (u : CField d) (hm : MultBound m 1)
    (he : ∀ ξ, (∫ x, phasor (inner ℝ ξ (F x)) ∂μ) = m ξ) :
    FT (∫ x, move (F x) u ∂μ) = hm.act (FT u) := by
  let T : CField d →L[ℂ] CField d := FT.toLinearIsometry.toContinuousLinearMap
  have hi := orb_integrable μ h u
  have hf := T.integrable_comp hi
  change T _ = _
  rw [← T.integral_comp_comm hi]
  apply ext_inner_left ℂ
  intro g
  rw [← integral_inner hf,L2.inner_def]
  refine Eq.trans ?_ ((mean_swap μ h g (FT u)).trans ?_)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [move_ft (F x) u] with ξ hx
    change inner ℂ (g ξ) (FT (move (F x) u) ξ) = _
    rw [hx,← smul_eq_mul,inner_smul_right]
  · apply integral_congr_ae
    filter_upwards [hm.ae (FT u)] with ξ hx
    rw [he,hx,← smul_eq_mul (m ξ) (FT u ξ),inner_smul_right]

end FLRW.Smoothing
