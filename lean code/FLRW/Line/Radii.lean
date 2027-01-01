import FLRW.Line.Coordinates
import FLRW.Line.Layer

/-! Rational radii suffice for measurable data, even for infinite averages. -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ}

abbrev PositiveRat := {q : ℚ // (0:ℝ) < q}

theorem centered_rat (f : ℝ → ℝ≥0∞) (x : ℝ) :
    centeredMaximal f x = intervalMaximal (fun r : PositiveRat => (r.val:ℝ)) f x := by
  let M := intervalMaximal (fun r : PositiveRat => (r.val:ℝ)) f x
  refine le_antisymm (iSup_le fun r => ?_) (iSup_le fun r => ?_)
  · change (∫⁻ y in ball x r.val, f y) / volume (ball x r.val) ≤ M
    have hr : 0 < r.val := r.2
    have hn := (ENNReal.ofReal_pos.mpr (show 0 < 2*r.val by positivity)).ne'
    rw [Real.volume_ball,ENNReal.div_le_iff hn ENNReal.ofReal_ne_top]
    have ht : Tendsto (fun s : ℝ => ENNReal.ofReal (2*s)) (𝓝[>] r.val)
        (𝓝 (ENNReal.ofReal (2*r.val))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousWithinAt
    apply ge_of_tendsto (ENNReal.Tendsto.const_mul ht (a := M) (Or.inl hn))
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show r.val < s from hs)
    have hp := hr.trans hq
    have hb : (∫⁻ y in ball x (q:ℝ), f y) / volume (ball x (q:ℝ)) ≤ M :=
      le_iSup (fun a : PositiveRat =>
        (∫⁻ y in ball x (a.val:ℝ), f y) / volume (ball x (a.val:ℝ))) ⟨q,hp⟩
    rw [Real.volume_ball,ENNReal.div_le_iff
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top] at hb
    exact (lintegral_mono_set (ball_subset_ball hq.le)).trans
      (hb.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith)) M))
  change (∫⁻ y in ball x (r.val:ℝ), f y) / volume (ball x (r.val:ℝ)) ≤ centeredMaximal f x
  exact le_iSup (fun s : Ioi (0:ℝ) =>
    (∫⁻ y in ball x s.val, f y) / volume (ball x s.val)) ⟨r.val,r.2⟩

def dirMax (i : Fin d) (f : Space d → ℝ≥0∞) (x : Space d) :=
  centeredMaximal (fun t => f (x + t • axis i)) 0

theorem dirMax_meas (i : Fin d) {f : Space d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (dirMax i f) := by
  unfold dirMax
  simp_rw [centered_rat]
  unfold intervalMaximal
  apply Measurable.iSup
  intro r
  apply Measurable.div_const
  exact Measurable.lintegral_prod_right
    (hf.comp ((continuous_fst.add (continuous_snd.smul continuous_const)).measurable))

end FLRW
