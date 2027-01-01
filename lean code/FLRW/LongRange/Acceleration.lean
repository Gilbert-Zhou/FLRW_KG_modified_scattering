import FLRW.LongRange.FreeTest
import FLRW.Flow.LogTime

/-! The acceleration identity tested only against smooth, compact spatial
probes. No global L² assumption on the power is made. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ContDiff
namespace FLRW
variable {d : ℕ} {M : Model d} {u : Path d}

namespace Probe
variable (ψ : Probe d)

def position (u : Path d) (t : ℝ) := inner ℝ ψ.vec (u t).1
def velocity (u : Path d) (t : ℝ) := inner ℝ ψ.vec (u t).2
def curvature (u : Path d) (t : ℝ) := inner ℝ ψ.lap (u t).1
def acceleration (M : Model d) (u : Path d) (t : ℝ) :=
  M.speedSq t * ψ.curvature u t - M.potential t * ψ.position u t +
  M.physicalRate t * ψ.nonlinear M (u t).1

theorem acceleration_cont (hu : M.EnergySolution u) (hp : M.p ≤ M.pc) :
    ContinuousOn (ψ.acceleration M u) forwardTime :=
  ((M.speedSq_cont.mul ((innerSL ℝ ψ.lap).continuous.comp_continuousOn hu.c1)).sub
    (M.potential_cont.mul ((innerSL ℝ ψ.vec).continuous.comp_continuousOn hu.c1))).add
    (M.physicalRate_cont.mul (hu.test_continuous hp ψ))

theorem acceleration_eq {t : ℝ} (hu : M.EnergySolution u) (hp : M.p ≤ M.pc)
    (ht : 0 ≤ t) (a b : ℝ) :
    a * ψ.velocity u t + b * ψ.acceleration M u t =
      ∫ x, a * (ψ.val x * (u t).2 x) +
       b * (M.speedSq t * (laplacian ψ.val x * (u t).1 x) -
         M.potential t * (ψ.val x * (u t).1 x) +
         M.physicalRate t * (ψ.val x * M.N ((u t).1 x))) := by
  have h1 := (ψ.mem.integrable_mul (Lp.memLp (u t).2)).const_mul a
  have h2 := (ψ.lap_mem.integrable_mul (Lp.memLp (u t).1)).const_mul (M.speedSq t)
  have h3 := (ψ.mem.integrable_mul (Lp.memLp (u t).1)).const_mul (M.potential t)
  have h4 := (ψ.nonlinear_integrable M (hu.testBound hp ht)).const_mul (M.physicalRate t)
  simp only [Pi.mul_apply] at h1 h2 h3
  rw [integral_add h1 (((h2.sub' h3).fun_add h4).const_mul b),integral_const_mul,integral_const_mul,
    integral_add (h2.sub' h3) h4,integral_sub h2 h3,integral_const_mul,integral_const_mul,
    integral_const_mul,velocity,acceleration,position,curvature,lap,vec,
    spatial_inner ψ.mem,spatial_inner ψ.lap_mem,spatial_inner ψ.mem,nonlinear]

theorem test_acceleration (hu : M.EnergySolution u) (hp : M.p ≤ M.pc)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) :
    (∫ t in Ioi (0:ℝ), deriv φ t * ψ.velocity u t + φ t * ψ.acceleration M u t) = 0 := by
  obtain ⟨U,G,hU,hG,_,h⟩ := hu.2
  have hr := (h _ (test_tensor hφ hk hs ψ.smooth ψ.compact)).2
  refine Eq.trans ?_ (congrArg Neg.neg hr.2 |>.trans neg_zero)
  rw [integral_future _ hr.1,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hU.2.2,hG.2.2,ae_restrict_mem measurableSet_Ioi] with t h1 h2 ht
  rw [ψ.acceleration_eq hu hp (le_of_lt ht),← integral_neg]
  apply integral_congr_ae
  filter_upwards [h1,h2] with x h3 h4
  simp only [dt_tensor hφ,lap_tensor,tensorTest,h3,h4,Model.physicalRate]
  ring

end Probe
end FLRW
