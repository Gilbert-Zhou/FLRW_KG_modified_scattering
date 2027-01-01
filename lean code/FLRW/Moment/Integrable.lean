import FLRW.Moment.Point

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

lemma bounded_test {f : Space d → ℝ} (hs : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn hs.continuousOn
  refine ⟨max 0 C,fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_right _ _)
  rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
  exact le_max_left _ _

lemma density_test_integrable {f : Space d → ℝ} (hs : Continuous f) (hc : HasCompactSupport f)
    (hv : Measurable V) (u : CField d) :
    Integrable (fun x => f (V x)*‖u x‖^2) := by
  obtain ⟨C,hC⟩ := bounded_test hs hc
  have hi := lp_sq_integrable u
  refine (hi.const_mul C).mono' ((((hs.measurable.comp hv).aestronglyMeasurable)).mul
    hi.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hC _) (sq_nonneg _)

lemma power_integrable (hR : 0 < R) (μ : ℝ) (hv : Measurable V) (u : CField d) :
    Integrable (fun x => powerTest μ R (V x)*‖u x‖^2) :=
  density_test_integrable (powerTest_smooth hR μ).continuous (powerTest_compact hR μ) hv u

lemma gapDensity_eq (μ r R y : ℝ) (u : CField d) (ξ : Space d) :
    gapDensity μ r R y u ξ =
      |bDensity μ r y u ξ - powerTest μ R (rescaled y ξ)*‖FT u ξ‖^2| := by
  rw [gapDensity,maskGap,bDensity,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖FT u ξ‖)]

lemma gap_integrable (hR : 0 < R) (hu : InH μ r u) (y : ℝ) :
    Integrable (gapDensity μ r R y u) := by
  exact ((bDensity_integrable hu y).sub (power_integrable hR μ (rescaled_meas y)
    (FT u))).abs.congr (.of_forall fun ξ => (gapDensity_eq _ _ _ _ _ ξ).symm)

end Model
end FLRW
