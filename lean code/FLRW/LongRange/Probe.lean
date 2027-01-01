import FLRW.LongRange.PowerTest
import FLRW.Weak.TimeAverage

/-! Compactly supported spatial probes for the nonlinear weak system. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ContDiff
namespace FLRW
variable {d : ℕ}

structure Probe (d : ℕ) where
  val : Space d → ℝ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val

namespace Probe
variable (ψ : Probe d) (M : Model d)

theorem mem : MemLp ψ.val 2 volume :=
  ψ.smooth.continuous.memLp_of_hasCompactSupport ψ.compact

theorem lap_mem : MemLp (laplacian ψ.val) 2 volume :=
  laplacian_mem ψ.smooth ψ.compact

def vec : RField d := ψ.mem.toLp _
def lap : RField d := ψ.lap_mem.toLp _

theorem abs_integrable : Integrable (fun x => |ψ.val x|) :=
  (ψ.smooth.continuous.integrable_of_hasCompactSupport ψ.compact).abs

theorem hasBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |ψ.val x| ≤ B := by
  obtain ⟨B,hB⟩ := ψ.compact.isCompact.exists_bound_of_continuousOn ψ.smooth.continuous.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x
  by_cases h : x ∈ tsupport ψ.val
  · rw [← Real.norm_eq_abs]
    exact (hB x h).trans (le_max_right _ _)
  rw [image_eq_zero_of_notMem_tsupport h,abs_zero]
  exact le_max_left _ _

def bound := ψ.hasBound.choose
theorem bound_nonneg : 0 ≤ ψ.bound := ψ.hasBound.choose_spec.1
theorem abs_le (x : Space d) : |ψ.val x| ≤ ψ.bound := ψ.hasBound.choose_spec.2 x

def nonlinear (u : RField d) := ∫ x, ψ.val x * M.N (u x)

theorem pointwise (x : Space d) (z : ℝ) :
    ‖ψ.val x * M.N z‖ ≤ |ψ.val x| + ψ.bound * |z| ^ M.testExponent := by
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left (M.N_growth z M.testExponent_p) (abs_nonneg _)).trans ?_
  rw [mul_add,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ψ.abs_le x) (rpow_nonneg (abs_nonneg _) _))

theorem nonlinear_integrable {u : RField d} {C : ℝ} (h : QBound M.testExponent u C) :
    Integrable (fun x => ψ.val x * M.N (u x)) := by
  have hi := (h.integral M.testExponent_pos).1
  simp only [Real.norm_eq_abs] at hi
  exact (ψ.abs_integrable.add (hi.const_mul ψ.bound)).mono'
    (ψ.smooth.continuous.aestronglyMeasurable.mul
      (M.N_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)))
    (Eventually.of_forall fun x => ψ.pointwise M x _)

end Probe
end FLRW
