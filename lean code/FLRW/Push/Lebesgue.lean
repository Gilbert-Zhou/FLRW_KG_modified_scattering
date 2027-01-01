import FLRW.Push.Complex
import FLRW.Flow.Harmonic

noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform ENNReal
namespace FLRW

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ}
  {f g : X → ℝ} {h : X → ℂ} {ν : Measure ℝ}

lemma HasPushDensity.on_sets (hh : HasPushDensity μ F h) (hF : Measurable F) :
    ∃ ρ : ℝ → ℂ, Integrable ρ ∧ ∀ S : Set ℝ, MeasurableSet S →
      (∫ x in F ⁻¹' S, h x ∂μ) = ∫ t in S, ρ t := by
  obtain ⟨_,ρ,hi,he⟩ := hh
  refine ⟨ρ,hi,fun S hs => ?_⟩
  have hb (t : ℝ) : ‖S.indicator (fun _ => (1:ℂ)) t‖ ≤ 1 := by
    by_cases ht : t ∈ S <;> simp [ht]
  rw [← integral_indicator (hs.preimage hF),← integral_indicator hs]
  refine Eq.trans ?_ ((he _ (measurable_const.indicator hs) hb).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    by_cases ht : F x ∈ S <;> simp [ht]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ S <;> simp [ht]

def doubleOsc (y t : ℝ) := phasor (-2*y*t)

lemma doubleOsc_continuous (y : ℝ) : Continuous (doubleOsc y) :=
  phasor_cont.comp (continuous_const.mul continuous_id)

lemma twice_fourier (ρ : ℝ → ℂ) (y : ℝ) :
    (∫ t, doubleOsc y t*ρ t) = 𝓕 ρ (y/π) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [doubleOsc,phasor,smul_eq_mul,show -2*π*t*(y/π) = -2*y*t by
    field_simp [pi_ne_zero]]

theorem HasPushDensity.vanishes (hh : HasPushDensity μ F h) :
    Tendsto (fun y : ℝ => ∫ x, doubleOsc y (F x)*h x ∂μ) atTop (𝓝 0) := by
  obtain ⟨_,ρ,hρ,he⟩ := hh
  have hy : Tendsto (fun y : ℝ => y/π) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const pi_pos).mono_right atTop_le_cocompact
  refine ((Real.zero_at_infty_fourier ρ).comp hy).congr (fun y => ?_)
  have hb (t : ℝ) : ‖doubleOsc y t‖ ≤ 1 := (phasor_norm _).le
  rw [he _ (doubleOsc_continuous y).measurable hb,twice_fourier]
  rfl

end FLRW
