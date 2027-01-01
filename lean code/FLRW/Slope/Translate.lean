import FLRW.Slope.Tame
import FLRW.Analysis.SobolevLp

/-! Strict Sobolev embedding of translated first differences. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d : ℕ} {s τ q X : ℝ} {u : CField d}

lemma step_phase (i : Fin d) (ξ : Space d) (z : ℝ) (ht : 0 < τ) (ht' : τ ≤ 1) :
    ‖phasor (z*ξ i)-1‖ ≤ 2 * min 1 (|z|^τ) * bracket ξ ^ τ := by
  have hp := bracket_pos ξ
  rcases le_total 1 (|z|^τ) with h | h
  · rw [min_eq_left h, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_phasor]
    linarith [one_le_rpow (one_le_bracket ξ) ht.le]
  rw [min_eq_right h]
  have he := phasor_holder ht ht' (z*ξ i) 0
  rw [show phasor 0 = 1 by simp [phasor], sub_zero, abs_mul,
    mul_rpow (abs_nonneg _) (abs_nonneg _),← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (abs_nonneg _) ((PiLp.norm_apply_le ξ i).trans (norm_le_bracket _)) ht.le)
      (by positivity))

lemma step_hBound (i : Fin d) (z : ℝ) (hu : InH (s+τ) 0 u)
    (ht : 0 < τ) (ht' : τ ≤ 1) :
    HBound s 0 (stepDiff i u z) (2 * min 1 (|z|^τ) * hNorm (s+τ) 0 u) := by
  have he : 0 ≤ min 1 (|z|^τ) := le_min zero_le_one (by positivity)
  apply hBound_of_fourier hu (by positivity)
  filter_upwards [stepDiff_ft i u z] with ξ hξ
  rw [hξ,norm_mul,weight_noLog,weight_noLog,rpow_add (bracket_pos _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (step_phase i ξ z ht ht') (norm_nonneg _)) (rpow_nonneg (bracket_pos ξ).le s)).trans_eq
    (by ring)

lemma step_qBound (i : Fin d) (z : ℝ) (hu : HBound (s+τ) 0 u X)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hq : 2 ≤ q) (hs : dimensionLoss d q < s) :
    QBound q (stepDiff i u z) ((2 * sobolevFactor d s q * X) * min 1 (|z|^τ)) := by
  have he : 0 ≤ min 1 (|z|^τ) := le_min zero_le_one (by positivity)
  have hh := step_hBound i z hu.1 ht ht'
  refine (hh.1.sobolev hq hs).mono ((mul_le_mul_of_nonneg_left
    (hh.2.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity)))
    (sobolevFactor_nonneg hs)).trans_eq ?_)
  ring

end FLRW
