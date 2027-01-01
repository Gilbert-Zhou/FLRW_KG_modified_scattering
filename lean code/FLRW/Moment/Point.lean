import FLRW.Moment.Gap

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

lemma missing_part (hy : 0 < y) (hR : 0 < R) (μ r : ℝ) (u : CField d) (ξ : Space d) :
    (1-ringMask R (rescaled y ξ))*bDensity μ r y u ξ ≤
      (innerBall d (y/R)).indicator (bDensity μ r y u) ξ +
      (innerBall d (R*y))ᶜ.indicator (bDensity μ r y u) ξ := by
  have hn := bDensity_nonneg μ r y u
  have hb := mul_le_of_le_one_left (hn ξ) (sub_le_self 1 (ringMask_unit R (rescaled y ξ)).1)
  by_cases h₁ : ξ ∈ innerBall d (y/R)
  · rw [indicator_of_mem h₁]
    exact hb.trans (le_add_of_nonneg_right (indicator_nonneg (fun x _ => hn x) _))
  rw [indicator_of_notMem h₁,zero_add]
  by_cases h₂ : ξ ∈ innerBall d (R*y)
  · rw [ringMask_middle hy hR h₁ h₂,sub_self,zero_mul]
    exact indicator_nonneg (fun x _ => hn x) _
  rw [indicator_of_mem (mem_compl h₂)]
  exact hb

def gapDensity (μ r R y : ℝ) (u : CField d) (ξ : Space d) :=
  maskGap μ r R y ξ * ‖FT u ξ‖^2

lemma gap_point (hR : 0 < R) (hε : 0 < ε) (μ r : ℝ) :
    ∀ᶠ y in atTop, ∀ (u : CField d) (ξ : Space d), gapDensity μ r R y u ξ ≤
      ε*‖FT u ξ‖^2 + ((innerBall d (y/R)).indicator (bDensity μ r y u) ξ +
        (innerBall d (R*y))ᶜ.indicator (bDensity μ r y u) ξ) := by
  filter_upwards [maskGap_local (d:=d) hR hε μ r,eventually_gt_atTop (0:ℝ)] with y hh hy u ξ
  refine (mul_le_mul_of_nonneg_right (hh ξ) (sq_nonneg (‖FT u ξ‖))).trans ?_
  rw [add_mul,mul_assoc]
  exact add_le_add le_rfl (missing_part hy hR μ r u ξ)

end Model
end FLRW
