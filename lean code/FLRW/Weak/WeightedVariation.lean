import FLRW.Weak.WeightedIntegral

/-! Application to the half-line, and localization of the source on a closed interval. -/
noncomputable section
open Set Filter MeasureTheory Topology
namespace FLRW
variable {d : ℕ} {s r l b : ℝ} {a : Amplitude d} {u : Path d} {f : ℝ → RField d}
  {F : ℝ → ℝ → ℝ} {M : Model d} {I : Set ℝ}

theorem continuous_hCoord (hw : CoerciveWeight d s r) (ha : (H d s r).OnPath a) :
    ContinuousOn (fun t => hCoord hw (a t)) forwardTime := by
  obtain ⟨A,hA,he⟩ := onPath_coords ha
  exact hA.continuousOn.congr fun t ht => (hCoord_eq hw (ha.1 t ht)).trans (he t ht).symm

theorem Model.weak_iff_weighted (hs : 1/2 ≤ s)
    (hu : (DataSpace d s).OnPath u)
    (hF : Measurable (Function.uncurry F)) (hf : ForceSection F u f)
    (hi : LocalH (coerciveWeight_of_nonneg (sub_nonneg.mpr hs)) forwardTime
      (fun t => complexify (f t)))
    (he : ∀ t ≥ (0:ℝ), M.Spectral t (a t) (u t)) :
    let w := coerciveWeight_of_nonneg (d := d) (show 0 ≤ s by linarith)
    WeakSystem M.speedSq (fun _ => 0) M.potential F u ↔
      PrimitiveOn forwardTime (fun t => hCoord w (a t))
        (fun t => hCoord w (M.source t (f t))) := by
  have ha := Model.spectral_onPath_backward hs he hu
  have hi' := hi.real_low isClosed_Ici.isLocallyClosed
  have h₁ := real_continuousOn (data_onPath_fst hu) (by linarith)
  have h₂ := real_continuousOn (data_onPath_snd hu) (sub_nonneg.mpr hs)
  exact (Model.weak_iff_primitive h₁ h₂ hF hf hi' he
    (field_continuousOn ha (by linarith)) (M.source_local hi')).trans
    (weighted_primitive_iff ordConnected_Ici isClosed_Ici.isLocallyClosed
      (M.source_localH hs hi) ha.1 (continuous_hCoord _ ha))

theorem localH_indicator {hw : CoerciveWeight d s r} (h : LocalH hw I a) (hk : IsCompact I) :
    LocalH hw forwardTime (I.indicator a) := by
  have he := (ae_restrict_iff' hk.measurableSet).mp h.1
  constructor
  · filter_upwards [ae_restrict_of_ae (s := forwardTime) he] with t ht
    by_cases hI : t ∈ I
    · rw [indicator_of_mem hI]
      exact ht hI
    rw [indicator_of_notMem hI]
    exact inH_zero _ _
  · have hm : (fun t => hCoord hw (I.indicator a t)) = I.indicator (fun t => hCoord hw (a t)) := by
      funext t
      by_cases hI : t ∈ I
      · rw [indicator_of_mem hI,indicator_of_mem hI]
      rw [indicator_of_notMem hI,indicator_of_notMem hI,hCoord_eq hw (inH_zero _ _),coord_zero]
    rw [hm]
    exact ((h.2.integrableOn_compact_subset (Subset.refl _) hk).integrable_indicator
      hk.measurableSet).locallyIntegrable.locallyIntegrableOn _

theorem Model.source_on_compact (M : Model d) (hs : 1/2 ≤ s)
    (hk : IsCompact I) (hp : I ⊆ forwardTime)
    (hi : LocalH (coerciveWeight_of_nonneg (sub_nonneg.mpr hs)) I (fun t => complexify (f t))) :
    LocalH (coerciveWeight_of_nonneg (show 0 ≤ s by linarith)) I
      (fun t => M.source t (f t)) := by
  have hi' : LocalH (coerciveWeight_of_nonneg (sub_nonneg.mpr hs)) forwardTime
      (fun t => complexify (I.indicator f t)) := by
    refine (localH_indicator hi hk).congr measurableSet_Ici ?_
    intro t _
    by_cases ht : t ∈ I <;> simp [ht]
  refine ((M.source_localH hs hi').mono hp).congr hk.measurableSet ?_
  intro t ht
  simp [ht]

end FLRW
