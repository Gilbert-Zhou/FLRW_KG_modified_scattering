import FLRW.SobolevPath
import FLRW.WeakVelocity

/-! Recover H^{s-1/2} time derivatives, including at the right endpoint t=0. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace FLRW

variable {d : ℕ} {s r : ℝ}

theorem hDeriv_of_coords {f F : Amplitude d} {g : CField d} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ y ≥ (0:ℝ), InH s r (f y)) (hg : InH s r g)
    (hF : ∀ y hy, F y = coord (hf y hy))
    (hd : HasDerivWithinAt F (coord hg) forwardTime t) : HDeriv s r f g t := by
  refine ⟨hg,(hasDerivWithinAt_iff_tendsto.mp hd).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h₁ := (hf y hy).sub (hf t ht)
  have h₂ := hg.real_smul (y-t)
  rw [hF y hy,hF t ht,Real.norm_eq_abs,← norm_coord (h₁.sub h₂),
    coord_sub h₁ h₂,coord_sub (hf y hy) (hf t ht),coord_real_smul hg]

theorem hDeriv_of_integral {f g : Amplitude d} (hw : CoerciveWeight d s r)
    (hf : ∀ y ≥ (0:ℝ), InH s r (f y)) (hg : (H d s r).OnPath g)
    (hi : ∀ y ≥ (0:ℝ), (∫ z in (0:ℝ)..y, g z) = f y - f 0)
    {t : ℝ} (ht : 0 ≤ t) : HDeriv s r f (g t) t := by
  obtain ⟨G,hG,hG'⟩ := onPath_coords hg
  let F := fun y => coord (hf 0 le_rfl) + ∫ z in (0:ℝ)..y, G z
  have hF (y : ℝ) (hy : 0 ≤ y) : F y = coord (hf y hy) := by
    apply synthesis_injective hw
    unfold F
    rw [map_add, ← (synthesis hw).intervalIntegral_comp_comm (hG.intervalIntegrable 0 y)]
    have he : (∫ z in (0:ℝ)..y, synthesis hw (G z)) = ∫ z in (0:ℝ)..y, g z := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le hy] at hz
      change synthesis hw (G z) = g z
      rw [hG' z hz.1, synthesis_apply, synthesise_coord]
    rw [he, hi y hy, synthesis_apply, synthesise_coord, synthesis_apply, synthesise_coord]
    abel
  have hd : HasDerivAt F (G t) t :=
    (hG.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  rw [hG' t ht] at hd
  exact hDeriv_of_coords ht hf (hg.1 t ht) hF hd.hasDerivWithinAt

variable {u : Path d} {c D V : ℝ → ℝ} {F : ℝ → ℝ → ℝ}

theorem WeakSystem.cauchyClass (hu : WeakSystem c D V F u)
    (hs : 1/2 ≤ s) (hc : (DataSpace d s).OnPath u) : CauchyClass s u := by
  have h₁ := real_continuousOn (data_onPath_fst hc) (by linarith)
  have h₂ := real_continuousOn (data_onPath_snd hc) (sub_nonneg.mpr hs)
  refine ⟨hc,fun t ht => hDeriv_of_integral (coerciveWeight_of_nonneg (sub_nonneg.mpr hs))
    ?_ (data_onPath_snd hc) ?_ ht⟩
  · intro y hy
    exact InH.mono ((data_onPath_fst hc).1 y hy) (by linarith : s - 1/2 ≤ s + 1/2) le_rfl
  · intro y hy
    have hi : IntervalIntegrable (fun z => (u z).2) volume 0 y :=
      (h₂.mono (show uIcc 0 y ⊆ forwardTime by
        rw [uIcc_of_le hy]; exact Icc_subset_Ici_self)).intervalIntegrable
    rw [complexify.intervalIntegral_comp_comm hi, hu.velocity_integral h₁ h₂ le_rfl hy, map_sub]

theorem Model.Solves.cauchyClass {M : Model d} (hu : M.Solves s u) (hs : 1/2 ≤ s) :
    CauchyClass s u :=
  WeakSystem.cauchyClass hu.2 hs hu.1

end FLRW
