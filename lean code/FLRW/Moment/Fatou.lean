import FLRW.Moment.Approx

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
variable {R ε : ℝ} {ξ : Space d}

lemma finite_via_tests {F : Space d → ℝ} {f : ℝ → Space d → ℝ}
    (hm : AEStronglyMeasurable F volume) (hn : ∀ x, 0 ≤ F x)
    (hf : ∀ R > (0:ℝ), Integrable (f R)) (hp : ∀ R > (0:ℝ), ∀ x, 0 ≤ f R x)
    (ht : ∀ x, Tendsto (fun R => f R x) atTop (𝓝 (F x)))
    (hb : ∀ᶠ R : ℝ in atTop, (∫ x, f R x) ≤ C) : Integrable F := by
  let k (R : ℝ) := max 1 R
  have hk (R : ℝ) : 0 < k R := zero_lt_one.trans_le (le_max_left _ _)
  have hl : Tendsto k atTop atTop := tendsto_atTop_mono (fun R => le_max_right (1:ℝ) R)
    tendsto_id
  refine ⟨hm,(hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr ?_⟩
  have he : (∫⁻ x, ENNReal.ofReal (F x)) =
      ∫⁻ x, liminf (fun R => ENNReal.ofReal (f (k R) x)) atTop := by
    apply lintegral_congr_ae
    filter_upwards with x
    exact ((ENNReal.continuous_ofReal.tendsto _).comp ((ht x).comp hl)).liminf_eq.symm
  rw [he]
  refine lt_of_le_of_lt ((lintegral_liminf_le' fun R =>
    (hf (k R) (hk R)).aemeasurable.ennreal_ofReal).trans ?_) (ENNReal.ofReal_lt_top (r:=C))
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [hl.eventually hb] with R hR
  rw [← ofReal_integral_eq_lintegral_ofReal (hf _ (hk R)) (.of_forall (hp _ (hk R)))]
  exact ENNReal.ofReal_le_ofReal hR

lemma cutMoment_point (M : Model d) (W : CField d) (G : Fin d → CField d) (hμ : 0 < μ)
    (x : Space d) :
    Tendsto (fun R => powerTest μ R (-(M.Gamma W G x))*‖W x‖^2)
      atTop (𝓝 (‖M.momentFunction W G μ x‖^2)) := by
  simpa only [momentFunction,Real.norm_eq_abs,sq_abs,mul_pow,norm_neg,mul_comm] using
    (powerTest_limit hμ (-(M.Gamma W G x))).mul_const (‖W x‖^2)

theorem LowBounds.finite_moment (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) (hμ : 0 < μ) :
    MemLp (M.momentFunction W G μ) 2 volume := by
  obtain ⟨C,hC⟩ := (h.viaTests hg hw ht).upper
  have hm := (M.moment_measurable W G μ).aestronglyMeasurable (μ:=volume)
  rw [memLp_two_iff_integrable_sq_norm hm]
  exact finite_via_tests (hm.norm.pow 2) (fun _ => sq_nonneg _)
    (fun _ hR => power_integrable hR μ (M.gamma_measurable W G).neg W)
    (fun _ _ x => mul_nonneg (powerTest_nn _ _ _) (sq_nonneg _)) (M.cutMoment_point W G hμ) hC

end Model
end FLRW
