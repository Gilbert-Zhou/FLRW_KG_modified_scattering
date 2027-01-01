import FLRW.Push.Absolute

noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform ENNReal
namespace FLRW

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ}
  {f g : X → ℝ} {h : X → ℂ} {ν : Measure ℝ}

/-- An L¹ density for the complex pushforward, tested on the unit ball
of bounded measurable functions (including all set indicators). -/
def HasPushDensity (μ : Measure X) (F : X → ℝ) (h : X → ℂ) : Prop :=
  Integrable h μ ∧ ∃ ρ : ℝ → ℂ, Integrable ρ ∧
    ∀ k : ℝ → ℂ, Measurable k → (∀ t, ‖k t‖ ≤ 1) →
      (∫ x, k (F x) * h x ∂μ) = ∫ t, k t * ρ t

lemma finite_positive_density (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (f x))) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)]
  exact ENNReal.ofReal_ne_top

lemma density_formula [IsFiniteMeasure ν] (ha : ν ≪ volume) (k : ℝ → ℂ) :
    (∫ t, k t ∂ν) = ∫ t, k t * (↑(ν.rnDeriv volume t).toReal : ℂ) := by
  have hh := integral_withDensity_eq_integral_toReal_smul
    (μ:=volume) (Measure.measurable_rnDeriv ν volume) (Measure.rnDeriv_lt_top ν volume) k
  rw [Measure.withDensity_rnDeriv_eq ν volume ha] at hh
  rw [hh]
  simp only [Complex.real_smul,mul_comm]

theorem push_positive (hF : Measurable F) (hf : FibreNull μ F f) (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) : HasPushDensity μ F (fun x => (f x:ℂ)) := by
  let μ' := μ.withDensity (fun x => ENNReal.ofReal (f x))
  letI : IsFiniteMeasure μ' := finite_positive_density hi hn
  let ν := μ'.map F
  have hρ : Integrable (fun t => (ν.rnDeriv volume t).toReal) :=
    Measure.integrable_toReal_rnDeriv
  refine ⟨hi.ofReal,_,hρ.ofReal,?_⟩
  intro k hk _
  have ha : ν ≪ volume := hf.pushforward hF hi
  refine Eq.trans ?_ (density_formula ha k)
  rw [show ν = μ'.map F from rfl, integral_map hF.aemeasurable hk.aestronglyMeasurable]
  unfold μ'
  rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hn x),Complex.real_smul,mul_comm]

end FLRW
