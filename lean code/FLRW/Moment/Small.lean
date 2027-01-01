import FLRW.Moment.Integrable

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

def SmallGap (μ r : ℝ) (g : Amplitude d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ᶠ y : ℝ in atTop,
    (∫ ξ, gapDensity μ r R y (g y) ξ) ≤ ε

lemma gap_estimate (hR : 0 < R) (hε : 0 < ε) (μ r : ℝ) :
    ∀ᶠ y in atTop, ∀ u : CField d, InH μ r u →
      (∫ ξ, gapDensity μ r R y u ξ) ≤ ε*‖u‖^2 +
        ((∫ ξ in innerBall d (y/R), bDensity μ r y u ξ) +
         (∫ ξ in (innerBall d (R*y))ᶜ, bDensity μ r y u ξ)) := by
  filter_upwards [gap_point (d:=d) hR hε μ r] with y hh u hu
  have h₁ := (lp_sq_integrable (FT u)).const_mul ε
  have h₂ := (bDensity_integrable hu y).indicator (ball_meas d (y/R))
  have h₃ := (bDensity_integrable hu y).indicator (ball_meas d (R*y)).compl
  refine (integral_mono (gap_integrable hR hu y) (h₁.add (h₂.add h₃)) (hh u)).trans_eq ?_
  rw [integral_add' h₁ (h₂.add h₃),integral_add' h₂ h₃,integral_const_mul,← lp_two_sq,
    FT.norm_map,integral_indicator (ball_meas _ _),integral_indicator (ball_meas _ _).compl]

theorem LowBounds.smallGap (h : M.LowBounds b U δ g W) (ht : TightDensity μ r g) :
    SmallGap μ r g := by
  intro ε he
  let C := U.err+‖W‖
  let t := ε/(C^2+2)
  have hc : 0 < C^2+2 := by positivity
  have hp := div_pos he hc
  filter_upwards [ht.2 t hp,eventually_gt_atTop (0:ℝ)] with R hR hr
  filter_upwards [gap_estimate hr hp μ r (d:=d),hR,eventually_ge_atTop (1:ℝ)] with y hy hh hy1
  refine (hy _ (ht.1 y hy1)).trans ?_
  have hn : ‖g y‖^2 ≤ C^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h.mass_bound (zero_le_one.trans hy1)) 2
  refine (add_le_add (mul_le_mul_of_nonneg_left hn hp.le) (add_le_add hh.1 hh.2)).trans_eq ?_
  dsimp only [t]
  field_simp
  ring

end Model
end FLRW
