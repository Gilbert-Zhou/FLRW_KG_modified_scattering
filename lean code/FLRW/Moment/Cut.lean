import FLRW.Moment.Mask
import FLRW.Moment.Translated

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

def powerTest (μ R : ℝ) (x : Space d) := ringMask R x * (‖x‖^μ)^2

lemma powerTest_even (μ R : ℝ) (x : Space d) :
    powerTest μ R (-x) = powerTest μ R x := by
  rw [powerTest,powerTest,norm_neg,ringMask_even]

lemma powerTest_nn (μ R : ℝ) (x : Space d) : 0 ≤ powerTest μ R x :=
  mul_nonneg (ringMask_unit _ _).1 (sq_nonneg _)

lemma powerTest_le (μ R : ℝ) (x : Space d) : powerTest μ R x ≤ (‖x‖^μ)^2 :=
  mul_le_of_le_one_left (sq_nonneg _) (ringMask_unit _ _).2

lemma powerTest_smooth (hR : 0 < R) (μ : ℝ) : ContDiff ℝ ∞ (@powerTest d μ R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Space d) (by positivity : 0 < 1/(2*R))] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    rw [powerTest,ringMask_inner hR hz.le,zero_mul]
  have hh : ContDiffAt ℝ ∞ (fun z : Space d => ‖z‖^μ) x :=
    (contDiffAt_id.norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  exact (ringMask_smooth R).contDiffAt.mul (hh.pow 2)

lemma powerTest_compact (hR : 0 < R) (μ : ℝ) : HasCompactSupport (@powerTest d μ R) := by
  apply Cutoff.compact_of_zero (R:=2*R)
  intro x hx
  rw [powerTest,ringMask_outer hR hx,zero_mul]

lemma powerTest_limit (hμ : 0 < μ) (x : Space d) :
    Tendsto (fun R => powerTest μ R x) atTop (𝓝 ((‖x‖^μ)^2)) := by
  by_cases hx : x = 0
  · simp [hx,powerTest,Real.zero_rpow hμ.ne']
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop ‖x‖,
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with R hr hx1 hx2
  have hi : 1/R ≤ ‖x‖ := by rw [one_div]; exact le_of_lt hx2
  rw [powerTest,ringMask_one hr hi hx1,one_mul]

end Model
end FLRW
