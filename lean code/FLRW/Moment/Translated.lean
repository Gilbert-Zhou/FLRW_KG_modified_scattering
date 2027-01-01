import FLRW.Moment.Comparison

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

lemma test_self (φ : Space d → ℂ) (V : Space d → Space d) (u : CField d) :
    testPair φ V u u = ∫ x, φ (V x) * (↑(‖u x‖^2) : ℂ) := by
  simp only [testPair,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

lemma test_rotated (M : Model d) (φ : Space d → ℂ) (V : Space d → Space d)
    (y : ℝ) (W : CField d) :
    testPair φ V (M.R y W) (M.R y W) = testPair φ V W W := by
  rw [test_self,test_self]
  apply integral_congr_ae
  filter_upwards [M.R_norm_ae y W] with x hx
  rw [hx]

theorem LowBounds.translatedMeasure (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun y : ℝ => ∫ ξ, φ (rescaled y ξ) * (↑(‖FT (g y) ξ‖^2) : ℂ))
      atTop (𝓝 (∫ x, φ (-(M.Gamma W G x)) * (↑(‖W x‖^2) : ℂ))) := by
  have ht := h.test_comparison hg hw (A:=g) (B:=fun y => M.R y W)
    (fun _ hy => h.mass_bound (zero_le_one.trans hy)) h.free_limit
    (fun y _ => (M.R_norm y W).le) hs hc
  simp only [M.test_rotated,test_self,Pi.neg_apply] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp ht)

lemma test_smooth {f : Space d → ℝ} (hs : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (↑(f x) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hs

lemma test_support {f : Space d → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (fun x => (↑(f x) : ℂ)) :=
  hc.comp_left Complex.ofReal_zero

theorem LowBounds.real_test (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) {f : Space d → ℝ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Tendsto (fun y : ℝ => ∫ ξ, f (rescaled y ξ) * ‖FT (g y) ξ‖^2)
      atTop (𝓝 (∫ x, f (-(M.Gamma W G x)) * ‖W x‖^2)) := by
  have ht := h.translatedMeasure hg hw (test_smooth hs) (test_support hc)
  simp only [← Complex.ofReal_mul,integral_complex_ofReal] at ht
  simpa only [Function.comp_def,Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp ht

end Model
end FLRW
