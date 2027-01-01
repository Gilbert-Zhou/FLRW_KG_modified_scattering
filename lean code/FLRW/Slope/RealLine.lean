import FLRW.Slope.Levels

/-! Real line estimate by exhaustion with strictly positive levels. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ENNReal
namespace FLRW.Slope
open Hardy
variable {g f : ℝ → ℝ} {q β : ℝ}

lemma positive (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hi : Integrable (fun x => (f x)^2)) (hq : 1 ≤ q) (hβ : 0 ≤ β) (hb : β < 1) :
    (∫⁻ x in {x | 0 < f x}, ENNReal.ofReal (density q β |f x| |g x|)) ≤
      ENNReal.ofReal (lineCost q β) * lineEnergy g q β := by
  let U (n : ℕ) := {x | 1/((n:ℝ)+1) < f x}
  have hU : Monotone U := by
    intro i j hij x hx
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij : (i:ℝ) ≤ j) 1)) hx
  have hs : {x | 0 < f x} ⊆ ⋃ n, U n := by
    intro x hx
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (show 0 < f x from hx))
    exact mem_iUnion.mpr ht.exists
  refine le_trans (lintegral_mono_set hs) ?_
  rw [setLIntegral_iUnion_of_directed _ hU.directed_le]
  exact iSup_le fun n => on_level hd hg hi hq hβ hb (by positivity)

lemma lineEnergy_neg (g : ℝ → ℝ) (q β : ℝ) :
    lineEnergy (fun x => -g x) q β = lineEnergy g q β := by
  unfold lineEnergy
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  simp only [jump,neg_sub_neg,abs_sub_comm (g y) (g x)]

lemma real_line (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hi : Integrable (fun x => (f x)^2)) (hq : 1 ≤ q) (hβ : 0 < β) (hb : β < 1) :
    (∫⁻ x, ENNReal.ofReal (density q β |f x| |g x|)) ≤
      ENNReal.ofReal (2 * lineCost q β) * lineEnergy g q β := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hn := positive (f := fun t => -f t) (g := fun t => -g t) (fun t => (hd t).neg)
    hg.neg (by simpa only [neg_sq]) hq hβ.le hb
  simp only [abs_neg, lineEnergy_neg] at hn
  have h := (lintegral_union_le (fun x => ENNReal.ofReal (density q β |f x| |g x|))
    {x | 0 < f x} {x | 0 < -f x}).trans (add_le_add (positive hd hg hi hq hβ.le hb) hn)
  have he : {x | 0 < f x} ∪ {x | 0 < -f x} = {x | f x ≠ 0} := by
    ext x
    simp only [mem_union,mem_ofPred_eq,neg_pos]
    exact (or_comm.trans ne_iff_lt_or_gt.symm)
  rw [he,← add_mul,← ENNReal.ofReal_add (lineCost_pos q β).le
    (lineCost_pos q β).le,← two_mul] at h
  rw [← lintegral_indicator (show MeasurableSet {x | f x ≠ 0} from
    hf.measurable (measurableSet_singleton 0).compl)] at h
  refine le_trans (lintegral_mono fun x => ?_) h
  by_cases hx : f x = 0
  · simp [density,hx,zero_rpow (neg_ne_zero.mpr hβ.ne')]
  rw [indicator_of_mem (show x ∈ {x | f x ≠ 0} from hx)]

end FLRW.Slope
