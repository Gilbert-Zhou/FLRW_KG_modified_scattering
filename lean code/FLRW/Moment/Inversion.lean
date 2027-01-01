import FLRW.Moment.Pair
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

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

lemma test_integrable (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (𝓕 φ) :=
  (𝓕 (hc.toSchwartzMap hs)).integrable

lemma test_char (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ξ : Space d) :
    (∫ z, phasor (inner ℝ ξ ((2*π) • z)) * 𝓕 φ z) = φ ξ := by
  have hi := congrFun (hs.continuous.fourierInv_fourier_eq
    (hs.continuous.integrable_of_hasCompactSupport hc) (test_integrable hs hc)) ξ
  rw [Real.fourierInv_eq'] at hi
  refine Eq.trans ?_ hi
  apply integral_congr_ae
  filter_upwards with z
  rw [real_inner_smul_right,real_inner_comm ξ z,phasor,smul_eq_mul]

lemma test_mult_meas (hv : Measurable V) :
    Measurable (fun z : Space d × Space d => phasor (inner ℝ (V z.2) ((2*π) • z.1))) := by
  have hc : Continuous (fun z : Space d × Space d => phasor (inner ℝ z.2 ((2*π) • z.1))) := by
    apply phasor_cont.comp
    fun_prop
  have hh := hc.measurable.comp (measurable_fst.prodMk (hv.comp measurable_snd))
  exact hh

lemma test_inverse (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hv : Measurable V) (u v : CField d) :
    testPair φ V u v = ∫ z, 𝓕 φ z * charPair V u v ((2*π) • z) := by
  let w (z x : Space d) := phasor (inner ℝ (V x) ((2*π) • z)) *
    (𝓕 φ z * inner ℂ (u x) (v x))
  have hi := (test_integrable hs hc).mul_prod (L2.integrable_inner (𝕜:=ℂ) u v)
  have hp := test_mult_meas hv
  have ht : Integrable (Function.uncurry w) (volume.prod volume) := by
    refine hi.norm.mono' (hp.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards with z
    simp only [Function.uncurry,w,norm_mul,phasor_norm,one_mul]
    exact le_rfl
  symm
  refine Eq.trans ?_ ((integral_integral_swap (f:=w) ht).trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    rw [charPair,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [osc,w,mul_left_comm]
  apply integral_congr_ae
  filter_upwards with x
  simp only [w,← mul_assoc,integral_mul_const,test_char hs hc]

lemma test_inv_integrable (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hv : Measurable V) (u v : CField d) :
    Integrable (fun z => 𝓕 φ z * charPair V u v ((2*π) • z)) := by
  have hi := test_integrable hs hc
  refine (hi.norm.mul_const (‖u‖*‖v‖)).mono' (hi.aestronglyMeasurable.mul
    ((charPair_cont hv u v).comp (continuous_id.const_smul (2*π))).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (charPair_bound hv _ _ _) (norm_nonneg _)

end Model
end FLRW
