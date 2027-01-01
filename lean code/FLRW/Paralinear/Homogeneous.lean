import FLRW.Paralinear.Decay

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

open Radial
namespace Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : ℂ → E} {k : ℝ}

lemma Homogeneous.disc (hh : Homogeneous k G) (h : LocalHolder θ C G)
    (hp : 0 < θ) (_hc : 0 ≤ C) (hL : 0 ≤ L) {z w : ℂ} (hz : ‖z‖ ≤ L) (hw : ‖w‖ ≤ L) :
    ‖G z - G w‖ ≤ C * 2^(k-θ) * L^(k-θ) * ‖z-w‖^θ := by
  rcases hL.eq_or_lt with he|hl
  · subst L
    rw [norm_le_zero_iff.mp hz,norm_le_zero_iff.mp hw,sub_self,norm_zero,sub_self,norm_zero,
      Real.zero_rpow hp.ne',mul_zero]
  have ht : 0 < 2*L := by positivity
  have hu := h (unitAt (2*L) w) (unitAt (2*L) z)
    (by rw [unit_norm ht,div_le_iff₀ ht]; linarith)
    (by rw [unit_sub ht,div_le_iff₀ ht]; linarith [norm_sub_le z w])
  rw [unit_sub ht] at hu
  have he (x : ℂ) : G x = (2*L)^k • G (unitAt (2*L) x) :=
    (congrArg G (unit_cancel ht x).symm).trans (hh _ ht _)
  calc
    _ = (2*L)^k * ‖G (unitAt (2*L) z) - G (unitAt (2*L) w)‖ := by
      rw [he z,he w,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    _ ≤ (2*L)^k * (C * (‖z-w‖/(2*L))^θ) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by
      rw [div_rpow (norm_nonneg _) ht.le,mul_assoc C,← mul_rpow (by norm_num : (0:ℝ) ≤ 2) hl.le,rpow_sub ht]
      ring

end Radial
namespace Model
variable (M : Model d)

lemma powerD_hom : Homogeneous M.k M.powerD := by
  intro A h z
  rw [powerD,powerD,smul_add,smul_smul,shear_hom M A h,norm_smul,Real.norm_of_nonneg h.le,
    mul_rpow h.le (norm_nonneg _)]

lemma magnitudeD_cont : Continuous M.magnitudeD := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z = 0
  · subst z
    have hp := M.k_pos
    have hh : Tendsto (fun w : ℂ => M.p * ‖w‖^M.k) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ => M.p * ‖w‖^M.k) := by
        exact continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr hp.le))
      simpa only [norm_zero,Real.zero_rpow hp.ne',mul_zero] using hc.tendsto 0
    have he : M.magnitudeD 0 = 0 := norm_le_zero_iff.mp (by
      simpa [Real.zero_rpow hp.ne'] using M.magnitudeD_norm 0)
    rw [ContinuousAt,he]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) M.magnitudeD_norm hh)
  exact (M.magnitudeD_smooth z h).continuousAt

end Model
end FLRW
