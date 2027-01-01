import FLRW.Analysis.Difference

/-! The converse uses Fatou and does not assume pointwise differentiability. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
variable {d : ℕ} {u v : CField d} {G H' : Fin d → CField d}

theorem inH_of_dq (hb : ∀ i : Fin d, ∃ C : ℝ, ∀ᶠ h in 𝓝[≠] (0:ℝ), ‖dq i h u‖ ≤ C) :
    InH 1 0 u := by
  have hm (i : Fin d) : MemLp (gradSymbol i u) 2 volume := by
    obtain ⟨C,hC⟩ := hb i
    let f := fun (h : ℝ) (ξ : Space d) => diffPhase h (ξ i) * FT u ξ
    have hf (h : ℝ) : AEStronglyMeasurable (f h) volume :=
      (Lp.aestronglyMeasurable _).congr (dq_ft i h u)
    have ht : ∀ᵐ ξ ∂volume, Tendsto (fun h => f h ξ) (𝓝[≠] 0) (𝓝 (gradSymbol i u ξ)) :=
      .of_forall fun ξ => (diffPhase_limit (ξ i)).mul_const _
    refine lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto (C := ENNReal.ofReal C)
      ?_ hf (gradSymbol_meas _ _) ht) ENNReal.ofReal_lt_top
    filter_upwards [hC] with h hh
    rw [eLpNorm_congr_ae (dq_ft i h u).symm]
    apply (ENNReal.le_ofReal_iff_toReal_le (Lp.memLp _).ne ((norm_nonneg _).trans hh)).mpr
    rwa [← Lp.norm_def,FT.norm_map]
  let G := fun i => FT.symm ((hm i).toLp _)
  apply inH_one_iff.mpr
  refine ⟨G,weakGradient_iff_fourier.mpr ?_⟩
  intro i
  rw [show FT (G i) = (hm i).toLp _ from FT.apply_symm_apply _]
  exact (hm i).coeFn_toLp.symm

theorem weakGradient_iff_dq :
    WeakGradient u G ↔ ∀ i, Tendsto (fun h => dq i h u) (𝓝[≠] 0) (𝓝 (G i)) := by
  refine ⟨fun h => h.dq_tendsto,fun h => ?_⟩
  have hu : InH 1 0 u := by
    apply inH_of_dq
    intro i
    refine ⟨‖G i‖+1,?_⟩
    exact (h i).norm.eventually (ge_mem_nhds (by linarith))
  have hg := gradient_spec hu
  have he : G = gradient hu :=
    funext fun i => tendsto_nhds_unique (h i) (hg.dq_tendsto i)
  rwa [he]

theorem WeakGradient.add (hu : WeakGradient u G) (hv : WeakGradient v H') :
    WeakGradient (u+v) (fun i => G i + H' i) := by
  apply weakGradient_iff_fourier.mpr
  intro i
  rw [map_add,map_add]
  filter_upwards [hu.spec i,hv.spec i,Lp.coeFn_add (FT u) (FT v),
    Lp.coeFn_add (FT (G i)) (FT (H' i))] with ξ hu' hv' h1 h2
  rw [h1,h2,Pi.add_apply,Pi.add_apply,hu',hv',mul_add]
  rfl

theorem WeakGradient.eq_zero [NeZero d] (hu : WeakGradient u G) (hz : ∀ i, G i = 0) :
    u = 0 := by
  have h0 : ∀ᵐ ξ ∂volume, (0 : CField d) ξ = 0 := Lp.coeFn_zero ℂ 2 volume
  have h : ∀ᵐ ξ ∂volume, ∀ i : Fin d, gradSymbol i u ξ = 0 := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [hu.spec i,h0] with ξ hξ h0'
    rw [← hξ,hz,map_zero,h0']
  have hx : ∀ᵐ ξ : Space d ∂volume, ξ ≠ 0 := by simp [ae_iff]
  apply FT.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hx,h,h0] with ξ hξ hi h0'
  rw [h0']
  by_contra hf
  apply hξ
  ext i
  have he := hi i
  simpa [gradSymbol,Complex.I_ne_zero,hf] using he

end FLRW
