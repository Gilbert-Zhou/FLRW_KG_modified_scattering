import FLRW.Weak.LinearAt

/-! Joint low-norm continuity and local time integrability of the source operator. -/
noncomputable section
open Set Filter MeasureTheory Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {t R : ℝ}

theorem source_spec_max (t : ℝ) (x : RField d) :
    M.Spectral (max t 0) (M.source t x) (0,x) := M.dataAmplitude_spec _ _

theorem source_max (t : ℝ) (x : RField d) : M.source (max t 0) x = M.source t x :=
  (M.source_spec (le_max_right t 0) x).unique_amp (M.source_spec_max t x) (le_max_right t 0)

theorem source_sub (t : ℝ) (x y : RField d) :
    M.source t (x-y) = M.source t x - M.source t y := by
  have h := (M.source_spec_max t x).sub (M.source_spec_max t y)
  rw [Prod.mk_sub_mk,sub_zero] at h
  exact (M.source_spec_max t _).unique_amp h (le_max_right t 0)

theorem source_smul (t c : ℝ) (x : RField d) : M.source t (c • x) = c • M.source t x := by
  have h := (M.source_spec_max t x).smul c
  rw [Prod.smul_mk,smul_zero] at h
  exact (M.source_spec_max t _).unique_amp h (le_max_right t 0)

theorem source_le (hR : max t 0 ≤ R) (x : RField d) :
    ‖M.source t x‖ ≤ M.backwardBound R * ‖x‖ := by
  have h := (M.source_spec_max t x).force_gain (s := 1/2) (le_max_right t 0) hR
    (by rw [sub_self]; exact inH_basic _)
  exact (norm_le_hNorm h.1 (by norm_num)).trans (by simpa using h.2)

theorem source_const_cont (x : RField d) : Continuous (fun t => M.source t x) := by
  have h : (H d (1/2-1/2) 0).OnPath (fun _ => complexify x) := by
    rw [sub_self]
    exact ⟨fun _ _ => inH_basic _,fun t _ => by
      change Tendsto (fun _ => hNorm 0 0 (complexify x - complexify x)) _ _
      simp only [sub_self,hNorm_zero]
      exact tendsto_const_nhds⟩
  have hc := field_continuousOn (M.source_onPath (s := 1/2) (F := fun _ => x) le_rfl h)
    (by norm_num)
  have hh : Continuous (fun y : ℝ => M.source (max y 0) x) :=
    hc.comp_continuous (continuous_id.max continuous_const) fun y => le_max_right y 0
  simp only [M.source_max] at hh
  exact hh

theorem source_joint : Continuous (fun z : ℝ × RField d => M.source z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let L := max z.1 0 + 1
  have hL : max z.1 0 < L := lt_add_of_pos_right _ one_pos
  have h : Tendsto (fun y : ℝ × RField d => M.source y.1 (y.2 - z.2)) (𝓝 z) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he : Tendsto (fun y : ℝ × RField d => M.backwardBound L * ‖y.2 - z.2‖)
        (𝓝 z) (𝓝 0) := by
      simpa using (((continuous_snd.tendsto z).sub_const z.2).norm.const_mul (M.backwardBound L))
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
    filter_upwards [((continuous_fst.max continuous_const).tendsto z).eventually
      (gt_mem_nhds hL)] with y hy
    exact M.source_le (le_of_lt hy) _
  have ha := h.add (((M.source_const_cont z.2).comp continuous_fst).tendsto z)
  unfold ContinuousAt
  simpa only [Function.comp_apply,M.source_sub,sub_add_cancel,zero_add] using ha

theorem local_linear_growth {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {A : ℝ × E → G} {C : ℝ → ℝ} (hc : Continuous A)
    (hb : ∀ {t B : ℝ}, max t 0 ≤ B → ∀ x, ‖A (t,x)‖ ≤ C B * ‖x‖)
    {f : ℝ → E} (hi : LocallyIntegrableOn f forwardTime volume) :
    LocallyIntegrableOn (fun t => A (t,f t)) forwardTime volume := by
  apply (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr
  intro K hs hk
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  have h := hi.integrableOn_compact_subset hs hk
  have hm : AEStronglyMeasurable (fun t => (t,f t)) (volume.restrict K) :=
    continuous_id.aestronglyMeasurable.prodMk h.aestronglyMeasurable
  have hg : AEStronglyMeasurable (fun t => A (t,f t)) (volume.restrict K) :=
    hc.comp_aestronglyMeasurable hm
  refine (h.norm.const_mul (C B)).mono' hg ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with t ht
  have hbt : t ≤ B := (le_abs_self t).trans (hB t ht)
  exact hb ((max_eq_left (show 0 ≤ t from hs ht)).le.trans hbt) _

theorem source_local {f : ℝ → RField d} (hi : LocallyIntegrableOn f forwardTime volume) :
    LocallyIntegrableOn (fun t => M.source t (f t)) forwardTime volume :=
  local_linear_growth (C := M.backwardBound) M.source_joint (fun h => M.source_le h) hi

end FLRW.Model
