import FLRW.Push.Lebesgue
import FLRW.Moment.Limit

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}
open scoped FourierTransform ContDiff
variable {φ : Space d → ℂ} {A B : Amplitude d}
open scoped ComplexConjugate

def crossDensity (M : Model d) (φ : Space d → ℂ) (W : CField d) (G : Fin d → CField d)
    (x : Space d) := φ (-(M.Gamma W G x))*W x^2

lemma cross_integrable (M : Model d) (W : CField d) (G : Fin d → CField d)
    (hs : Continuous φ) (hc : HasCompactSupport φ) : Integrable (M.crossDensity φ W G) := by
  have hi := density_test_integrable hs.norm hc.norm (M.gamma_measurable W G).neg W
  refine hi.mono' (((hs.measurable.comp (M.gamma_measurable W G).neg).aestronglyMeasurable).mul
    ((Lp.aestronglyMeasurable W).pow 2)) ?_
  filter_upwards with x
  simp only [crossDensity,norm_mul,norm_pow,Pi.neg_apply]
  exact le_rfl

theorem cross_push (M : Model d) (hg : WeakGradient W G) (hw : Rep W w)
    (hs : Continuous φ) (hc : HasCompactSupport φ) (h0 : φ 0 = 0) :
    HasPushDensity volume (fun x => M.phaseRate (W x)) (M.crossDensity φ W G) := by
  refine push_complex (M.phaseRate_cont.measurable.comp (Lp.stronglyMeasurable W).measurable)
    ((M.gamma_fibre hg hw).of_support ?_) (M.cross_integrable W G hs hc)
  intro x hx
  simp [crossDensity,hx,h0]

lemma phase_square (M : Model d) (y : ℝ) (z : ℂ) :
    phase M.κ M.k y z ^ 2 = doubleOsc y (M.phaseRate z)*z^2 := by
  have h : phase M.κ M.k y z = phasor (-y*M.phaseRate z)*z := by
    rw [phaseRate,show -y*(M.κ*‖z‖^M.k) = -M.κ*y*‖z‖^M.k by ring,mul_comm]
    rfl
  rw [h,mul_pow,sq (phasor _),← phasor_add,doubleOsc,
    show -y*M.phaseRate z+-y*M.phaseRate z = -2*y*M.phaseRate z by ring]

lemma conj_inner (z w : ℂ) : inner ℂ (conj z) w = w*z := by
  simp [RCLike.inner_apply]

lemma cross_rotation (M : Model d) (φ : Space d → ℂ) (W : CField d) (G : Fin d → CField d)
    (y : ℝ) :
    testPair φ (-M.Gamma W G) (conjugation (M.R y W)) (M.R y W) =
      ∫ x, doubleOsc y (M.phaseRate (W x)) * M.crossDensity φ W G x := by
  apply integral_congr_ae
  filter_upwards [conjugation_ae (M.R y W),M.R_ae y W] with x hx he
  rw [hx,conj_inner,← sq,he,M.phase_square,Pi.neg_apply,crossDensity,mul_left_comm]

end Model
end FLRW
