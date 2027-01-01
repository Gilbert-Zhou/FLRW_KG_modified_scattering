import FLRW.LongRange.FreeTest
import FLRW.LongRange.Vanishing
import FLRW.LongRange.LateBound
import FLRW.Flow.Uniform
import FLRW.Flow.Profiles

/-! Keep the comparison wave exact. The free oscillation is used only to
extract a periodic leading term, at a strict suborder of 1/2. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {u w : Path d} {B : CField d}

def LongComparison (M : Model d) (u w : Path d) :=
  StrongCompares u w ∨ (M.p ≤ 2 ∧ Compares u w)

theorem LongComparison.weak (hc : M.LongComparison u w)
    (hu : M.EnergySolution u) (hw : M.Linear (1/2) w) : Compares u w := by
  rcases hc with h|h
  · refine squeeze_zero' (Eventually.of_forall fun t => add_nonneg (norm_nonneg _) (norm_nonneg _))
      ?_ h
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact dataNorm_controls (u t - w t)
      ((show InData (1/2) (u t) from hu.1.1 _ ht).sub (hw.1.1 _ ht))
  exact h.2

theorem LongComparison.position (hc : M.LongComparison u w) (hp : M.p ≤ M.pc)
    (hu : M.EnergySolution u) (hw : M.Linear (1/2) w) :
    QSmall M.testExponent (fun t => (u t).1 - (w t).1) atTop := by
  rcases hc with h|⟨h,hc⟩
  · apply QSmall.of_sobolev M.testExponent_two (s := 1)
      (by linarith [M.testExponent_loss hp]) h
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hh := ((show InData (1/2) (u t) from hu.1.1 _ ht).sub (hw.1.1 _ ht)).1
    norm_num at hh
    rw [← map_sub] at hh
    rw [dataNorm_energy]
    exact ⟨hh,le_add_of_nonneg_right (norm_nonneg _)⟩
  · rw [testExponent,max_eq_left h]
    exact QSmall.of_L2 hc.position

theorem free_difference (hp : M.p ≤ M.pc) (hB : InH (1/2) 0 B)
    (hs : ∀ t ≥ (0:ℝ), M.Spectral t B (w t)) :
    QSmall M.testExponent (fun t => (w t).1 - M.C₀ t B) atTop := by
  obtain ⟨s,hq,hs'⟩ := exists_between (M.testExponent_loss hp)
  have h0 := (dimensionLoss_nonneg d M.testExponent_two).trans_lt hq
  let a := 1/2 - s
  have ha : 0 < a := sub_pos.mpr hs'
  have h2 : a ≤ 2 := by unfold a; linarith
  have hb : InH (s+a) 0 B := by rwa [show s+a = 1/2 by unfold a; ring]
  have h := ((timePower_decay (mul_pos M.ν_pos ha)).const_mul (√2*M.posConstant)).mul_const
    (hNorm (s+a) 0 B)
  rw [mul_zero,zero_mul] at h
  apply QSmall.of_sobolev M.testExponent_two hq h
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa only [neg_mul] using (hs t ht).position_estimate ht ha.le h2 hb

theorem LongComparison.nonlinear (hc : M.LongComparison u w) (hp : M.p ≤ M.pc)
    (hu : M.EnergySolution u) (hw : M.Linear (1/2) w) (hB : InH (1/2) 0 B)
    (hs : ∀ t ≥ (0:ℝ), M.Spectral t B (w t)) (ψ : Probe d) :
    Tendsto (fun t => ψ.nonlinear M (u t).1 - ψ.nonlinear M (M.C₀ t B)) atTop (𝓝 0) := by
  have he := (hc.position hp hu hw).add (free_difference hp hB hs) (one_le_two.trans M.testExponent_two)
  have h := hB.sobolev M.testExponent_two (M.testExponent_loss hp)
  apply ψ.tendsto_difference M (u := fun t => (u t).1) (v := fun t => M.C₀ t B)
    (Eventually.of_forall fun t => test_free h t)
  simpa only [sub_add_sub_cancel] using he

end FLRW.Model
