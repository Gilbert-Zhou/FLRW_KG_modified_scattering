import FLRW.Line.GN
import Mathlib.Analysis.Convex.Integral

/-! Jensen on arbitrary finite intervals. The normalisation is the interval length. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Hardy
variable {g : ℝ → ℝ} {a b q : ℝ}

lemma cint (hg : Continuous g) : IntegrableOn g (Ioo a b) :=
  hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma cpow (hg : Continuous g) (hq : 0 ≤ q) :
    Continuous (fun x => |g x| ^ q) :=
  hg.abs.rpow_const (fun _ => Or.inr hq)

lemma cavg (hg : Continuous g) (hq : 1 ≤ q) (hab : a < b) :
    (b-a) * |(b-a)⁻¹ * ∫ y in Ioo a b, g y| ^ q ≤
      ∫ y in Ioo a b, |g y| ^ q := by
  have hr := sub_pos.mpr hab
  have hq' : 0 ≤ q := zero_le_one.trans hq
  have hn : volume (Ioo a b) ≠ 0 := by rw [volume_Ioo]; exact (ENNReal.ofReal_pos.mpr hr).ne'
  have ht : volume (Ioo a b) ≠ ⊤ := by rw [volume_Ioo]; exact ENNReal.ofReal_ne_top
  have h := (convexOn_rpow hq).map_set_average_le
    (continuous_id.rpow_const (fun _ => Or.inr hq')).continuousOn isClosed_Ici hn ht
    (f := fun y => |g y|) (.of_forall fun y => mem_Ici.mpr (abs_nonneg (g y))) (cint hg.abs) (cint (cpow hg hq'))
  rw [setAverage_eq, setAverage_eq, volume_real_Ioo, max_eq_left hr.le, smul_eq_mul,
    smul_eq_mul] at h
  have he : |∫ y in Ioo a b, g y| ≤ ∫ y in Ioo a b, |g y| := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := volume.restrict (Ioo a b)) g)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
  exact (le_inv_mul_iff₀ hr).mp
    ((rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left he (by positivity)) hq').trans h)

lemma meanZero (hg : Continuous g) (hq : 1 ≤ q) (hab : a < b)
    (hm : (∫ y in Ioo a b, g y) = 0) (x : ℝ) :
    (b-a) * |g x|^q ≤ ∫ y in Ioo a b, |g x - g y| ^ q := by
  have hr := sub_pos.mpr hab
  have he : (b-a)⁻¹ * (∫ y in Ioo a b, g x - g y) = g x := by
    rw [integral_sub (cint continuous_const) (cint hg), setIntegral_const, hm,
      volume_real_Ioo, max_eq_left hr.le, smul_eq_mul, sub_zero, inv_mul_cancel_left₀ hr.ne']
  simpa only [he] using cavg (g := fun y => g x - g y) (continuous_const.sub hg) hq hab

end FLRW.Hardy
