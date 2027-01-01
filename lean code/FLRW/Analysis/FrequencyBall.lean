import FLRW.Analysis.Representation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Bernstein at q=∞ by Cauchy–Schwarz in an angular-frequency ball. -/
noncomputable section
open Set Real MeasureTheory PDE.Analysis.Fourier
namespace FLRW
variable {d : ℕ} {R : ℝ} {f : CField d}

def InBall (R : ℝ) (f : CField d) : Prop :=
  ∀ᵐ ξ ∂volume, R < ‖ξ‖ → FT f ξ = 0

def ballConst (d : ℕ) := (volume.real (Metric.closedBall (0 : Space d) 1)) ^ ((1:ℝ)/2)
def bernsteinConst (d : ℕ) := unitaryFourierFactor (Space d) * ballConst d

theorem bernsteinConst_nonneg (d : ℕ) : 0 ≤ bernsteinConst d :=
  mul_nonneg unitaryFourierFactor_pos.le (rpow_nonneg measureReal_nonneg _)

theorem ballIndicator_norm (d : ℕ) (hR : 0 ≤ R) :
    (eLpNorm ((Metric.closedBall (0 : Space d) R).indicator (fun _ => (1:ℝ))) 2
      volume).toReal = ballConst d * R ^ ((d:ℝ)/2) := by
  rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet
    two_ne_zero ENNReal.ofNat_ne_top,enorm_one,one_mul,← ENNReal.toReal_rpow,
    ← measureReal_def,Measure.addHaar_real_closedBall' _ _ hR]
  simp only [Space,finrank_euclideanSpace_fin,ENNReal.toReal_ofNat,ballConst]
  rw [Real.mul_rpow (pow_nonneg hR _) measureReal_nonneg,← Real.rpow_natCast_mul hR,mul_comm]
  congr 2
  ring

theorem InBall.fourier_L1 (h : InBall R f) (hR : 0 ≤ R) :
    Integrable ((FT f) : Space d → ℂ) ∧
      (∫ ξ, ‖FT f ξ‖) ≤ ballConst d * R ^ ((d:ℝ)/2) * ‖f‖ := by
  let S := Metric.closedBall (0 : Space d) R
  have hm := memLp_indicator_const (μ := volume) (s := S) 2
    measurableSet_closedBall.nullMeasurableSet (1:ℝ)
      (Or.inr (measure_closedBall_lt_top.ne))
  have he : (fun ξ => ‖FT f ξ‖) =ᵐ[volume] fun ξ => S.indicator (fun _ => (1:ℝ)) ξ * ‖FT f ξ‖ := by
    filter_upwards [h] with ξ hξ
    by_cases hS : ξ ∈ S
    · rw [indicator_of_mem hS,one_mul]
    · have h' : R < ‖ξ‖ := by simpa [S,Metric.mem_closedBall] using hS
      rw [hξ h',norm_zero,mul_zero]
  refine ⟨(integrable_norm_iff (Lp.aestronglyMeasurable _)).mp
    ((hm.integrable_mul (Lp.memLp (FT f)).norm).congr he.symm),?_⟩
  rw [integral_congr_ae he,← ballIndicator_norm _ hR,← FT.norm_map f,Lp.norm_def]
  exact integral_mul_norm_le hm (Lp.memLp (FT f))

theorem InBall.bernstein_top (h : InBall R f) (hR : 0 ≤ R) :
    Bounded f ∧ supNorm f ≤ bernsteinConst d * R ^ ((d:ℝ)/2) * ‖f‖ := by
  obtain ⟨hi,hb⟩ := h.fourier_L1 hR
  refine (representative_rep hi).bounded fun x => (representative_bound hi x).trans ?_
  refine (mul_le_mul_of_nonneg_left hb unitaryFourierFactor_pos.le).trans_eq ?_
  unfold bernsteinConst
  ring

end FLRW
