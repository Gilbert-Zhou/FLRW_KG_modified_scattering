import FLRW.Dyadic.Squares
import FLRW.Linear.LocalComparison

/-! Summation criteria with arbitrary finite comparison sets. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {s r C : ℝ} {u : CField d} {g : ℕ → ℝ} {F : ℕ → Space d → ℝ}

structure SpectralSeries (g : ℕ → ℝ) (F : ℕ → Space d → ℝ) : Prop where
  nn : ∀ j ξ, 0 ≤ F j ξ
  int : ∀ j, Integrable (F j)
  mass : ∀ j, g j = ∫ ξ, F j ξ

lemma SpectralSeries.nonneg (h : SpectralSeries g F) (j : ℕ) : 0 ≤ g j := by
  rw [h.mass j]
  exact integral_nonneg (h.nn _)

lemma SpectralSeries.upper (h : SpectralSeries g F) (hu : InH s r u)
    (he : ∀ t : Finset ℕ, ∀ᵐ ξ ∂volume, ∑ j ∈ t, F j ξ ≤ C*hDensity s r u ξ) :
    Summable g ∧ ∑' j, g j ≤ C * hNorm s r u^2 := by
  have hb (t : Finset ℕ) : ∑ j ∈ t, g j ≤ C * hNorm s r u^2 := by
    simp_rw [h.mass]
    rw [← integral_finsetSum _ (fun j _ => h.int j),hNorm_sq hu,← integral_const_mul]
    exact integral_mono_ae (integrable_finsetSum _ (fun j _ => h.int j))
      (hu.integrable_density.const_mul _) (he t)
  have hn : 0 ≤ g := h.nonneg
  exact ⟨summable_of_sum_le hn hb,Real.tsum_le_of_sum_le hn hb⟩

lemma SpectralSeries.sum_integral (h : SpectralSeries g F) (hg : Summable g) :
    (∫⁻ ξ, ∑' j, ENNReal.ofReal (F j ξ)) = ENNReal.ofReal (∑' j, g j) := by
  rw [lintegral_tsum (f := fun j ξ => ENNReal.ofReal (F j ξ))
      (fun j => (h.int j).aemeasurable.ennreal_ofReal),
      ENNReal.ofReal_tsum_of_nonneg h.nonneg hg]
  refine tsum_congr fun j => ?_
  rw [h.mass j,ofReal_integral_eq_lintegral_ofReal (h.int j) (.of_forall (h.nn j))]

lemma SpectralSeries.lower (h : SpectralSeries g F) (hc : 0 ≤ C) (hg : Summable g)
    (he : ∀ᵐ ξ ∂volume, ∃ t : Finset ℕ, hDensity s r u ξ ≤ C * ∑ j ∈ t, F j ξ) :
    InH s r u ∧ hNorm s r u ^ 2 ≤ C * ∑' j, g j := by
  have ht : 0 ≤ᵐ[volume] hDensity s r u := .of_forall (hDensity_nonneg _ _ _)
  have hb : (∫⁻ ξ, ENNReal.ofReal (hDensity s r u ξ)) ≤ ENNReal.ofReal (C * ∑' j, g j) := by
    rw [ENNReal.ofReal_mul hc,← h.sum_integral hg,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [he] with ξ hx
    obtain ⟨t,ht⟩ := hx
    refine (ENNReal.ofReal_le_ofReal ht).trans ?_
    rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_sum_of_nonneg (fun i _ => h.nn i ξ)]
    exact mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum _) bot_le
  have hi : Integrable (hDensity s r u) :=
    ⟨hDensity_meas _ _ _,(hasFiniteIntegral_iff_ofReal ht).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  have hu := inH_iff_density.mpr hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi ht,← hNorm_sq hu] at hb
  exact ⟨hu,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (tsum_nonneg h.nonneg))).mp hb⟩

end FLRW
