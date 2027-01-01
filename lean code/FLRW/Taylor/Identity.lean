import FLRW.Taylor.Realizes

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {i : Fin d} {u : CField d} {m : ℝ → ℂ}
  {H : Space d → ℝ → ℂ} {S : ℝ}

lemma symbol_eq (hs : 0 < S) (hz : m 0 = 0) (hi : Integrable (kernel m S 1))
    (i : Fin d) (u : CField d) (ξ : Space d) :
    (∫⁻ z, ENNReal.ofReal (symbolEnergy i u m S z ξ)) =
      ENNReal.ofReal (moment m S) * ENNReal.ofReal (dirDensity S i u ξ) := by
  obtain ⟨hk,he⟩ := section_integral hs hz hi (ξ i)
  have hn (z : ℝ) : 0 ≤ symbolEnergy i u m S z ξ :=
    mul_nonneg (kernel_nn ..) (sq_nonneg _)
  unfold symbolEnergy
  rw [← ofReal_integral_eq_lintegral_ofReal (hk.mul_const (‖FT u ξ‖^2)) (.of_forall hn),
    integral_mul_const,he,← ENNReal.ofReal_mul (moment_nn _ _),mul_assoc]
  rfl

lemma Realizes.identity (h : Realizes i u m H) (hH : Continuous (Function.uncurry H))
    (hs : 0 < S) (hm : Continuous m) (hz : m 0 = 0) (hi : Integrable (kernel m S 1)) :
    energy S H = ENNReal.ofReal (moment m S) *
      ∫⁻ ξ, ENNReal.ofReal (dirDensity S i u ξ) := by
  have ha : Measurable (Function.uncurry fun x z =>
      ENNReal.ofReal (diffWeight S z * ‖H x z‖^2)) :=
    (((diffWeight_meas S).comp measurable_snd).mul (hH.norm.pow 2).measurable).ennreal_ofReal
  have hb : AEMeasurable (Function.uncurry fun z ξ =>
      ENNReal.ofReal (symbolEnergy i u m S z ξ)) (volume.prod volume) :=
    (symbol_meas hm i u S).aemeasurable.ennreal_ofReal
  unfold energy
  rw [lintegral_lintegral_swap ha.aemeasurable]
  simp_rw [h.section_eq S]
  rw [lintegral_lintegral_swap hb,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr (symbol_eq hs hz hi i u)

lemma Realizes.upper (h : Realizes i u m H) (hH : Continuous (Function.uncurry H))
    (hs : 0 < S) (hm : Continuous m) (hz : m 0 = 0) (hi : Integrable (kernel m S 1))
    (hu : InH S 0 u) :
    energy S H ≤ ENNReal.ofReal (moment m S * hNorm S 0 u^2) := by
  obtain ⟨ha,hb⟩ := hu.direction hs.le i
  rw [h.identity hH hs hm hz hi,← ofReal_integral_eq_lintegral_ofReal ha
    (.of_forall (dirDensity_nonneg _ _ _)),← ENNReal.ofReal_mul (moment_nn _ _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb (moment_nn _ _))

end FLRW.Taylor
