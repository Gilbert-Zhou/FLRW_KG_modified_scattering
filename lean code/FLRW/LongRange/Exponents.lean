import FLRW.Analysis.SobolevLp
import FLRW.Energy
import FLRW.Linear.Frequency

/-! The subcritical Sobolev margins for the two independent hypotheses of
Theorem 1.5, and the exact cancellation in the potential energy. -/
noncomputable section
open MeasureTheory Set Real
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {t : ℝ}

theorem long_exponent (hp : M.p ≤ M.pc) : (d:ℝ) * (M.p-1) < 4 := by
  have h := hp.trans_lt M.pc_lt
  exact (mul_comm _ _).trans_lt ((lt_div_iff₀ M.d_pos).mp (by linarith : M.p-1 < 4/(d:ℝ)))

theorem long_sobolev (hp : M.p ≤ M.pc) : dimensionLoss d (M.p+1) < 1 := by
  have he : dimensionLoss d (M.p+1) = (d:ℝ) * (M.p-1) / (2*(M.p+1)) := by
    have h := M.p_pos
    unfold dimensionLoss
    field_simp
    ring
  rw [he, div_lt_iff₀ (by linarith [M.power])]
  linarith [long_exponent hp,M.power]

theorem long_half (hp : M.p ≤ M.pc) (h2 : 2 < M.p) : dimensionLoss d M.p < 1/2 := by
  have he : dimensionLoss d M.p = (d:ℝ) * (M.p-2) / (2*M.p) := by
    have h := M.p_pos
    unfold dimensionLoss
    field_simp
  rw [he,div_lt_iff₀ (by linarith)]
  linarith [long_exponent hp,M.d_ge]

theorem long_power_integrable (hp : M.p ≤ M.pc) {u : RField d}
    (hu : InH 1 0 (complexify u)) :
    Integrable (fun x => |u x| ^ (M.p+1)) ∧
      M.potentialIntegral u ≤
        (sobolevFactor d 1 (M.p+1) * hNorm 1 0 (complexify u)) ^ (M.p+1) := by
  have h := (hu.sobolev (by linarith [M.power] : 2 ≤ M.p+1) (long_sobolev hp)).real
  simpa only [potentialIntegral,Real.norm_eq_abs] using h.integral (by linarith [M.power])

theorem power_scale (M : Model d) :
    M.α * dimensionLoss d (M.p+1) * (M.p+1) = M.β := by
  have h := M.p_pos
  unfold dimensionLoss β Model.h k
  field_simp
  ring

theorem time_scale_cancel (M : Model d) (ht : 0 ≤ t) :
    ((T t ^ M.α) ^ dimensionLoss d (M.p+1)) ^ (M.p+1) = T t ^ M.β := by
  rw [← Real.rpow_mul (T_pos ht).le,← Real.rpow_mul (T_pos ht).le, M.power_scale]

theorem speed_inv (M : Model d) (ht : 0 ≤ t) : (T t ^ M.α)⁻¹ = M.speed t :=
  (rpow_neg (T_pos ht).le _).symm

end FLRW.Model
