import FLRW.Direction.Gradient
import Mathlib.MeasureTheory.Measure.Hausdorff
open MeasureTheory Filter Topology Set
open scoped NNReal
#check LipschitzOnWith.hausdorffMeasure_image_le
#check MeasureTheory.hausdorffMeasure_real
#check lipschitzOnWith_iff_dist_le_mul
#check Set.InjOn.leftInvOn_invFunOn
#check mem_nhds_iff_exists_Ioo_subset
#print axioms LipschitzOnWith.hausdorffMeasure_image_le
#print axioms MeasureTheory.hausdorffMeasure_real
#print axioms lipschitzOnWith_iff_dist_le_mul
#print axioms Set.InjOn.leftInvOn_invFunOn
#print axioms mem_nhds_iff_exists_Ioo_subset
example {g : ℝ → ℝ} {K : ℝ≥0} {s : Set ℝ} (hg : LipschitzOnWith K g s)
    (hs : volume s = 0) : volume (g '' s) = 0 := by
  have h := hg.hausdorffMeasure_image_le (d:=1) zero_le_one
  rw [hausdorffMeasure_real, hs, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h
