import FLRW.Branch.Action
import FLRW.Branch.Free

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
variable {p : Path d} {c : ℝ → ℂ}

lemma limit_from_bound {A B E : ℝ → ℝ} (hb : Tendsto B atTop (𝓝 C))
    (he : Tendsto E atTop (𝓝 0)) (ha : ∀ᶠ y in atTop, |A y-B y| ≤ E y) :
    Tendsto A atTop (𝓝 C) := by
  rw [← tendsto_sub_nhds_zero_iff] at hb ⊢
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mp hb).add he
  rw [zero_add] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [ha] with y hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_comm]
  exact (abs_sub_le _ (B y) _).trans (add_le_add hy le_rfl)

lemma hNorm_change (hu : InH μ r u) (hv : InH μ r v) :
    |hNorm μ r u-hNorm μ r v| ≤ hNorm μ r (u-v) := by
  rw [← norm_coord hu,← norm_coord hv,← norm_coord (hu.sub hv),coord_sub]
  exact abs_norm_sub_norm_le _ _

lemma transfer_limit (ht : ∀ᶠ y in atTop, InH μ r (A y) ∧ InH μ r (B y))
    (hb : Tendsto (fun y => hNorm μ r (B y) / growthFactor μ r y) atTop (𝓝 C))
    (he : Tendsto (fun y => hNorm μ r (A y-B y) / growthFactor μ r y) atTop (𝓝 0)) :
    Tendsto (fun y => hNorm μ r (A y) / growthFactor μ r y) atTop (𝓝 C) := by
  refine limit_from_bound hb he ?_
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with y hy hy1
  have hp := growth_pos hy1 μ r
  rw [← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (hNorm_change hy.1 hy.2) hp.le

theorem LowBounds.action_limit (h : M.LowBounds b U δ g W) (hg : WeakGradient W G)
    (hw : Rep W w) (ht : TightDensity μ r g) (hμ : 0 < μ) (he : M.AmplitudeOf p g) :
    Tendsto (fun y => M.action μ r (time y) (M.v p (time y))/growthFactor μ r y)
      atTop (𝓝 (M.moment W G μ)) := by
  have ha := (h.momentLimit hg hw ht hμ).pow 2
  have hh := M.actionGap_limit.mul ha
  rw [zero_mul] at hh
  refine sqrt_ratio_limit ?_ (M.moment_nonneg _ _ _) (limit_from_bound ha hh ?_)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    exact div_nonneg (sqrt_nonneg _) (growth_pos hy _ _).le
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have h₀ := zero_le_one.trans hy
  have hp := growth_pos hy μ r
  rw [div_pow,div_pow,← sub_div,abs_div,abs_of_pos (pow_pos hp 2),← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((he.at_time h₀).action_gap (time_nonneg h₀) (ht.1 y hy)) (sq_nonneg _)

end Model
end FLRW
