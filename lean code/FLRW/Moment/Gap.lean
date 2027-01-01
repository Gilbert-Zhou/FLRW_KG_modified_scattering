import FLRW.Moment.Uniform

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

def maskGap (μ r R y : ℝ) (ξ : Space d) :=
  |bWeight μ r y ξ^2 - powerTest μ R (rescaled y ξ)|

lemma maskGap_even (μ r R y : ℝ) (ξ : Space d) :
    maskGap μ r R y (-ξ) = maskGap μ r R y ξ := by
  simp only [maskGap,rescaled,smul_neg,bWeight,weight_neg,powerTest_even]

lemma maskGap_local (hR : 0 < R) (hε : 0 < ε) (μ r : ℝ) :
    ∀ᶠ y in atTop, ∀ ξ : Space d, maskGap μ r R y ξ ≤ ε +
      (1-ringMask R (rescaled y ξ))*bWeight μ r y ξ^2 := by
  filter_upwards [weight_uniform (d:=d) (by positivity : 0 < 1/(2*R)) (2*R) μ r hε]
    with y hy ξ
  let z := rescaled y ξ
  let k := ringMask R z
  have hk : k ∈ Icc (0:ℝ) 1 := ringMask_unit _ _
  have he : |k * (bWeight μ r y ξ ^ 2 - (‖z‖^μ)^2)| ≤ ε := by
    by_cases ha : ‖z‖ ≤ 1/(2*R)
    · simp [k,ringMask_inner hR ha,hε.le]
    by_cases hb : 2*R ≤ ‖z‖
    · simp [k,ringMask_outer hR hb,hε.le]
    rw [abs_mul,abs_of_nonneg hk.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk.2).trans (hy ξ
      ⟨(not_le.mp ha).le,(not_le.mp hb).le⟩)
  have hw : 0 ≤ (1-k)*bWeight μ r y ξ^2 :=
    mul_nonneg (sub_nonneg.mpr hk.2) (sq_nonneg _)
  change |bWeight μ r y ξ^2 - k*(‖z‖^μ)^2| ≤ ε + (1-k)*bWeight μ r y ξ^2
  rw [show bWeight μ r y ξ^2 - k*(‖z‖^μ)^2 =
    k*(bWeight μ r y ξ^2 - (‖z‖^μ)^2) + (1-k)*bWeight μ r y ξ^2 by ring]
  exact (abs_add_le _ _).trans (add_le_add he (abs_of_nonneg hw).le)

lemma ringMask_middle (hy : 0 < y) (hR : 0 < R) (h₁ : ξ ∉ innerBall d (y/R))
    (h₂ : ξ ∈ innerBall d (R*y)) : ringMask R (rescaled y ξ) = 1 := by
  apply ringMask_one hR
  · rw [rescaled_norm hy,le_div_iff₀ hy,div_mul_eq_mul_div,one_mul]
    exact (not_le.mp h₁).le
  rw [rescaled_norm hy,div_le_iff₀ hy]
  exact h₂

end Model
end FLRW
