import FLRW.Flow.Centered

/-! Uniform size and Lipschitz estimates for K. -/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW

theorem periodic_integral_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {C L : ℝ} (hL : 0 < L) (hb : ∀ r, ‖f r‖ ≤ C)
    (hper : Function.Periodic (fun t => ∫ r in (0:ℝ)..t, f r) L) (t : ℝ) :
    ‖∫ r in (0:ℝ)..t, f r‖ ≤ C * L := by
  obtain ⟨y,hy,he⟩ := hper.exists_mem_Ico₀ hL t
  rw [he]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (fun r _ => hb r)).trans ?_
  rw [sub_zero,abs_of_nonneg hy.1]
  exact mul_le_mul_of_nonneg_left hy.2.le ((norm_nonneg _).trans (hb t))

namespace Model
variable {d : ℕ} (M : Model d) {z w : ℂ} {L : ℝ}

def primitiveConst := 2 * π * M.oscillatoryConst

theorem primitiveConst_pos : 0 < M.primitiveConst :=
  mul_pos (by positivity) M.oscillatoryConst_pos

theorem K_norm (z : ℂ) (t : ℝ) :
    ‖M.K z t‖ ≤ M.primitiveConst * ‖z‖ ^ M.p := by
  exact (periodic_integral_bound (by positivity : 0 < 2 * π)
    (M.oscillatory_norm z) (M.K_periodic z) t).trans_eq (by unfold primitiveConst; ring)

theorem KD_norm (z : ℂ) (t : ℝ) :
    ‖M.KD z t‖ ≤ M.primitiveConst * M.p * ‖z‖ ^ M.k := by
  exact (periodic_integral_bound (by positivity : 0 < 2 * π)
    (M.oscillatoryD_norm z) (M.KD_periodic z) t).trans_eq (by unfold primitiveConst; ring)

theorem K_lipschitz (t : ℝ) (hz : ‖z‖ ≤ L) (hw : ‖w‖ ≤ L) :
    ‖M.K z t - M.K w t‖ ≤ M.primitiveConst * M.p * L ^ M.k * ‖z-w‖ := by
  apply (convex_closedBall (0:ℂ) L).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (M.K_space x t).hasFDerivWithinAt) _
    (by simpa [Metric.mem_closedBall] using hw) (by simpa [Metric.mem_closedBall] using hz)
  intro x hx
  have h : ‖x‖ ≤ L := by simpa [Metric.mem_closedBall] using hx
  exact (M.KD_norm x t).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) h M.k_pos.le) (mul_pos M.primitiveConst_pos M.p_pos).le)

end Model
end FLRW
