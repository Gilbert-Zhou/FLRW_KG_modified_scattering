import FLRW.Moment.Inversion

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

theorem LowBounds.test_comparison (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (hA : ∀ y ≥ (1:ℝ), ‖A y‖ ≤ C)
    (hB : Tendsto (fun y => ‖A y-B y‖) atTop (𝓝 0))
    (hD : ∀ y ≥ (1:ℝ), ‖B y‖ ≤ D)
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun y : ℝ => testPair φ (rescaled y) (FT (A y)) (FT (g y)) -
      testPair φ (-M.Gamma W G) (B y) (M.R y W)) atTop (𝓝 0) := by
  have hv := (M.gamma_measurable W G).neg
  let f (y : ℝ) (z : Space d) :=
    charPair (rescaled y) (FT (A y)) (FT (g y)) ((2*π) • z) -
      charPair (-M.Gamma W G) (B y) (M.R y W) ((2*π) • z)
  let k := C*(U.err+‖W‖)+D*‖W‖
  have ht : Tendsto (fun y => ∫ z, 𝓕 φ z * f y z) atTop (𝓝 (∫ _ : Space d, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖𝓕 φ z‖*k)
      ?_ ?_ ((test_integrable hs hc).norm.mul_const _) ?_
    · filter_upwards with y
      refine (test_integrable hs hc).aestronglyMeasurable.mul ?_
      exact (((charPair_cont (rescaled_meas y) (FT (A y)) (FT (g y))).sub
        (charPair_cont hv (B y) (M.R y W))).comp
          (show Continuous (fun z : Space d => (2*π) • z) by fun_prop)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
      filter_upwards with z
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h1 := charPair_bound (rescaled_meas y) (FT (A y)) (FT (g y)) ((2*π) • z)
      have h2 := charPair_bound hv (B y) (M.R y W) ((2*π) • z)
      rw [FT.norm_map,FT.norm_map] at h1
      rw [M.R_norm] at h2
      exact (norm_sub_le _ _).trans (add_le_add (h1.trans (mul_le_mul (hA y hy)
        (h.mass_bound (zero_le_one.trans hy)) (norm_nonneg _) ((norm_nonneg _).trans (hA y hy))))
          (h2.trans (mul_le_mul_of_nonneg_right (hD y hy) (norm_nonneg _))))
    · filter_upwards with z
      simpa only [mul_zero] using (h.characteristics hg hw hA hB ((2*π) • z)).const_mul (𝓕 φ z)
  rw [integral_zero] at ht
  refine ht.congr (fun y => ?_)
  rw [test_inverse hs hc (rescaled_meas y),test_inverse hs hc hv,
    ← integral_sub (test_inv_integrable hs hc (rescaled_meas y) _ _)
      (test_inv_integrable hs hc hv _ _)]
  simp only [f,mul_sub]

end Model
end FLRW
