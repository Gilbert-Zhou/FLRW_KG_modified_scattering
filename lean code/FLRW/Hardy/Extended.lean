import FLRW.Hardy.Absorb

/-! Extended integrals allow summation over components without assuming finiteness. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Hardy
variable {g : ℝ → ℝ} {a b q β : ℝ}

def energy (g : ℝ → ℝ) (q β a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo a b, ∫⁻ y in Ioo a b, ENNReal.ofReal (jump g q β x y)

lemma energy_iff (hg : Measurable g) :
    energy g q β a b < ⊤ ↔ Integrable (Function.uncurry (jump g q β))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  have hj := jump_meas hg q β
  let μ := (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))
  have hn : 0 ≤ᵐ[μ] Function.uncurry (jump g q β) :=
    .of_forall fun p => jump_nn g q β p.1 p.2
  have he := hasFiniteIntegral_iff_ofReal hn
  unfold μ at he
  rw [lintegral_prod _ hj.ennreal_ofReal.aemeasurable] at he
  exact ⟨fun h => ⟨hj.aestronglyMeasurable,he.mpr h⟩,fun h => he.mp h.2⟩

lemma energy_eq (hJ : Integrable (Function.uncurry (jump g q β))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))) :
    energy g q β a b =
      ENNReal.ofReal (∫ x in Ioo a b, ∫ y in Ioo a b, jump g q β x y) := by
  have h := ofReal_integral_eq_lintegral_ofReal hJ
    (.of_forall fun p => jump_nn g q β p.1 p.2)
  rw [integral_prod _ hJ,lintegral_prod _
    hJ.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at h
  exact h.symm

lemma left_extended (hg : Continuous g) (hq : 1 ≤ q) (hβ : 0 ≤ β) (hb : β < 1)
    (hab : a < b) (hm : (∫ y in Ioo a b, g y) = 0) :
    (∫⁻ x in Ioo a b, ENNReal.ofReal (weight g q β a x)) ≤
      ENNReal.ofReal (leftCost q β) * energy g q β a b := by
  by_cases he : energy g q β a b < ⊤
  · have hj := (energy_iff hg.measurable).mp he
    have hi := (integrable_indicator_iff measurableSet_Ioo).mp
      (left_int hg (zero_le_one.trans hq) hb hab)
    have hn : 0 ≤ᵐ[volume.restrict (Ioo a b)] weight g q β a := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simpa only [left, indicator_of_mem hx,Pi.zero_apply] using left_nn g q β a b x
    rw [energy_eq hj,← ENNReal.ofReal_mul (leftCost_pos q β).le,
      ← ofReal_integral_eq_lintegral_ofReal hi hn]
    exact ENNReal.ofReal_le_ofReal (left_bound hg hq hβ hb hab hm hj)
  rw [not_lt_top_iff.mp he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (leftCost_pos q β)).ne']
  exact le_top

end FLRW.Hardy
