import FLRW.Push.Axis
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

noncomputable section
open MeasureTheory Filter Set Topology Real
open scoped FourierTransform ENNReal
namespace FLRW

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ}
  {f g : X → ℝ} {h : X → ℂ} {ν : Measure ℝ}

/-- The density vanishes a.e. on the inverse image of each null Borel set. -/
def FibreNull {E : Type*} [Zero E] (μ : Measure X) (F : X → ℝ) (f : X → E) : Prop :=
  ∀ N : Set ℝ, MeasurableSet N → volume N = 0 → ∀ᵐ x ∂μ, F x ∈ N → f x = 0

lemma FibreNull.of_support {E D : Type*} [Zero E] [Zero D] {u : X → E} {v : X → D}
    (hu : FibreNull μ F u) (hv : ∀ x, u x = 0 → v x = 0) : FibreNull μ F v := by
  intro N hm hn
  filter_upwards [hu N hm hn] with x hx hh
  exact hv _ (hx hh)

lemma FibreNull.pushforward (hf : FibreNull μ F f) (hF : Measurable F) (hi : Integrable f μ) :
    (μ.withDensity (fun x => ENNReal.ofReal (f x))).map F ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro N hm hn
  rw [Measure.map_apply hF hm,withDensity_apply_eq_zero' hi.aemeasurable.ennreal_ofReal]
  refine measure_mono_null ?_ (ae_iff.mp (hf N hm hn))
  intro x hx h
  exact hx.1 (by rw [h hx.2,ENNReal.ofReal_zero])

lemma Model.gamma_fibre {d : ℕ} (M : Model d) {W : CField d} {G : Fin d → CField d}
    {w : Space d → ℂ} (hg : WeakGradient W G) (hw : Rep W w) :
    FibreNull volume (fun x => M.phaseRate (W x)) (M.Gamma W G) := by
  intro N hm hn
  filter_upwards [ae_all_iff.mpr (fun i => M.axis_null hg hw i hm hn)] with x hx hN
  by_cases he : W x = 0
  · simp [Gamma,he]
  ext i
  by_contra hn'
  exact hx i he hn' hN

end FLRW
