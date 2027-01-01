import FLRW.Direction.Gradient
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped NNReal
namespace FLRW
variable {f : ℝ → ℝ} {S N : Set ℝ} {x a : ℝ} {n : ℕ}

lemma restricted_preimage_null (hN : volume N = 0) (hS : MapsTo f S N)
    (hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (n:ℝ)*dist (f x) (f y)) :
    volume S = 0 := by
  have hi : InjOn f S := by
    intro x hx y hy he
    have h := hb x hx y hy
    rw [he,dist_self,mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  have hl := hi.leftInvOn_invFunOn
  have hv : LipschitzOnWith (n:ℝ≥0) (Function.invFunOn f S) (f '' S) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hl hx,hl hy]
    simpa using hb x hx y hy
  have h := hv.hausdorffMeasure_image_le (d:=1) zero_le_one
  rw [hausdorffMeasure_real,measure_mono_null hS.image_subset hN,mul_zero] at h
  have hsub : S ⊆ Function.invFunOn f S '' (f '' S) :=
    fun x hx => ⟨f x,mem_image_of_mem f hx,hl hx⟩
  exact measure_mono_null hsub (nonpos_iff_eq_zero.mp h)

lemma inverse_radius (hh : HasDerivAt f a x) (ha : a ≠ 0) :
    ∃ n : ℕ, ∀ᶠ y in 𝓝 x, dist y x ≤ (n:ℝ)*dist (f y) (f x) := by
  have hp := abs_pos.mpr ha
  obtain ⟨n,hn⟩ := exists_nat_gt (|a|/2)⁻¹
  refine ⟨n,?_⟩
  have ht := hh.tendsto_slope.abs.eventually (lt_mem_nhds (half_lt_self hp))
  rw [eventually_nhdsWithin_iff] at ht
  filter_upwards [ht] with y hy
  by_cases h : y = x
  · simp [h]
  have hu := hy h
  rw [slope_def_field,abs_div] at hu
  rw [Real.dist_eq,Real.dist_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn.le (abs_nonneg (f y-f x)))
  rw [← div_eq_inv_mul,le_div_iff₀ (half_pos hp),mul_comm]
  exact ((lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mp hu).le

end FLRW
