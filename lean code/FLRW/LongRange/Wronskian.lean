import FLRW.LongRange.ProbeDerivative
import FLRW.LongRange.DataBounds

/-! Use a scalar mass oscillator multiplied by a compact spatial probe.
The exact comparison equation is unchanged. The two linear residuals
are kept explicitly and estimated separately. -/
noncomputable section
open Real MeasureTheory Set Topology Filter
namespace FLRW.Probe
variable {d : ℕ} {M : Model d} {u w : Path d} {a b : ℝ → ℝ} {t : ℝ} (ψ : Probe d)

def wronskian (u : Path d) (a b : ℝ → ℝ) (t : ℝ) :=
  a t * ψ.velocity u t - b t * ψ.position u t

def pairedRate (M : Model d) (u : Path d) (a : ℝ → ℝ) (t : ℝ) :=
  a t * (M.speedSq t * ψ.curvature u t - M.q / T t^2 * ψ.position u t +
    M.physicalRate t * ψ.nonlinear M (u t).1)

theorem pairingDerivative (hu : M.EnergySolution u) (hp : M.p ≤ M.pc)
    (ht : 0 < t) (ha : HasDerivAt a (b t) t)
    (hb : HasDerivAt b (-(M.m^2) * a t) t) :
    HasDerivAt (ψ.wronskian u a b) (ψ.pairedRate M u a t) t := by
  have h := (ha.mul (ψ.velocity_deriv hu hp ht)).sub (hb.mul (ψ.position_deriv hu ht))
  convert h using 1 <;> first | rfl | (unfold pairedRate acceleration Model.potential; ring)

theorem wronskian_bound (hu : M.EnergySolution u) (hw : M.Linear (1/2) w)
    (hc : M.LongComparison u w) (ha : LateBound a) (hb : LateBound b) :
    LateBound (ψ.wronskian u a b) := by
  obtain ⟨h₁,h₂⟩ := hc.late_bounds hu hw
  exact (ha.mul (h₂.observe ψ.vec)).sub (hb.mul (h₁.observe ψ.vec))

end FLRW.Probe
