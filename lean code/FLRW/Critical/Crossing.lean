import FLRW.Critical.PeakContinuity

noncomputable section
open Set Real
namespace FLRW
variable {x y L : ℝ} {f : ℝ → ℝ}

lemma compact_level (h : x ≤ y) (hc : ContinuousOn f (Icc x y)) (L : ℝ) :
    IsCompact {t ∈ Icc x y | f t = L} := by
  have hg := hc.comp_continuous (clampTime_cont x y) (fun z => clampTime_mem h z)
  have he : {t ∈ Icc x y | f t = L} = Icc x y ∩ {t | f (clampTime x y t) = L} := by
    ext t
    simp only [mem_ofPred_eq,mem_inter_iff]
    exact and_congr_right (fun ht => by rw [clampTime_fixed ht])
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq hg continuous_const)

theorem bootstrap_forward (hc : ContinuousOn f (Icc x y)) (hl : f x ≤ L)
    (hi : ∀ t ∈ Icc x y, (∀ z ∈ Icc x t, f z ≤ L) → f t < L) :
    ∀ t ∈ Icc x y, f t ≤ L := by
  intro t ht
  by_contra! he
  have hxy := ht.1.trans ht.2
  have hs := hc.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc ht.1 hs
    (show L ∈ Icc (f x) (f t) from ⟨hl,he.le⟩)
  obtain ⟨w,hw,hmin⟩ := (compact_level hxy hc L).exists_isLeast
    ⟨u,⟨hu.1,hu.2.trans ht.2⟩,heu⟩
  have ha : ∀ z ∈ Icc x w, f z ≤ L := by
    intro z hz
    by_contra! h
    have hzy := hz.2.trans hw.1.2
    obtain ⟨a,ha,ea⟩ := intermediate_value_Icc hz.1 (hc.mono (Icc_subset_Icc_right hzy))
      (show L ∈ Icc (f x) (f z) from ⟨hl,h.le⟩)
    have haw := hmin (show a ∈ {t ∈ Icc x y | f t = L} from ⟨⟨ha.1,ha.2.trans hzy⟩,ea⟩)
    exact h.ne (hw.2.symm.trans (congrArg f (le_antisymm (haw.trans ha.2) hz.2)))
  exact (hi _ hw.1 ha).ne hw.2

theorem bootstrap_backward (hc : ContinuousOn f (Icc x y)) (hr : f y ≤ L)
    (hi : ∀ t ∈ Icc x y, (∀ z ∈ Icc t y, f z ≤ L) → f t < L) :
    ∀ t ∈ Icc x y, f t ≤ L := by
  intro t ht
  by_contra! he
  have hxy := ht.1.trans ht.2
  have hs := hc.mono (Icc_subset_Icc_left ht.1)
  obtain ⟨u,hu,heu⟩ := intermediate_value_Icc' ht.2 hs
    (show L ∈ Icc (f y) (f t) from ⟨hr,he.le⟩)
  obtain ⟨w,hw,hmax⟩ := (compact_level hxy hc L).exists_isGreatest
    ⟨u,⟨ht.1.trans hu.1,hu.2⟩,heu⟩
  have ha : ∀ z ∈ Icc w y, f z ≤ L := by
    intro z hz
    by_contra! h
    have hxz := hw.1.1.trans hz.1
    obtain ⟨a,ha,ea⟩ := intermediate_value_Icc' hz.2 (hc.mono (Icc_subset_Icc_left hxz))
      (show L ∈ Icc (f y) (f z) from ⟨hr,h.le⟩)
    have haw := hmax (show a ∈ {t ∈ Icc x y | f t = L} from ⟨⟨hxz.trans ha.1,ha.2⟩,ea⟩)
    exact h.ne (hw.2.symm.trans (congrArg f (le_antisymm hz.1 (ha.1.trans haw))))
  exact (hi _ hw.1 ha).ne hw.2

end FLRW
