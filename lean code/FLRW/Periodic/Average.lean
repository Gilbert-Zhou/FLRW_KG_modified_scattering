import FLRW.Periodic.OffDiagonal
import FLRW.Periodic.Operator

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}


theorem mean_of_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} {b : E} (hf : Continuous f)
    (hg : ∀ t, HasDerivAt g (f t-b) t) (hp : Function.Periodic g (2*π)) :
    periodMean (2*π) f = b := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    ((hf.sub continuous_const).intervalIntegrable 0 (2*π))
  have he : g (2*π) = g 0 := by simpa using hp 0
  rw [he,sub_self,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero] at hh
  rw [periodMean,sub_eq_zero.mp hh,inv_smul_smul₀ (by positivity : (2:ℝ)*π ≠ 0)]

namespace Model
variable (M : Model d)

lemma forcingD_time (z : ℂ) : Continuous (M.forcingD z) := by
  have h := M.forcingD_cont.comp ((continuous_const (y := z)).prodMk (continuous_id (X := ℝ)))
  simpa only [Function.comp_def,Function.uncurry,id_eq] using h

lemma meanD_eq (z : ℂ) : periodMean (2*π) (M.forcingD z) = M.meanD z :=
  mean_of_primitive (M.forcingD_time z) (M.KD_deriv z) (M.KD_periodic z)

lemma offMean_eq (y : ℝ) (z : ℂ) :
    periodMean (2*π) (fun φ => M.offCoeff φ y z) = M.offMean y z := by
  refine mean_of_primitive ?_ (fun t => M.K₁_fast t y z) (M.K₁_periodic y z)
  unfold offCoeff
  simp_rw [← M.pickAnti_force]
  exact M.pickAnti.continuous.comp (M.forcingD_time _)

lemma pickAnti_smul_add (r : ℝ) (X Y : Der) :
    M.pickAnti (r • X + Y) = r • M.pickAnti X + M.pickAnti Y := by
  rw [map_add,M.pickAnti.map_smul]

lemma pickAnti_fast (φ y : ℝ) (z : ℂ) :
    M.pickAnti (M.fastD φ y z) = M.offCoeff φ y z - M.offMean y z := by
  rw [fastD,oscillatoryD,map_sub,M.pickAnti_force]
  rfl

theorem K₁_deriv (y : ℝ) (z : ℂ) :
    HasDerivAt (fun t => M.K₁ (M.fastAngle t) t z)
      ((M.m * exp y) • (M.offCoeff (M.fastAngle y) y z - M.offMean y z) +
        M.K₁slow (M.fastAngle y) y z) y := by
  have h := M.pickAnti.hasFDerivAt.comp_hasDerivAt y (M.K₂_deriv (M.fastAngle_deriv y) z)
  rw [M.pickAnti_smul_add,M.pickAnti_fast] at h
  simp only [Function.comp_def] at h
  unfold K₁ K₁slow
  exact h

lemma offMean_le (y : ℝ) (z : ℂ) :
    ‖M.offMean y z‖ ≤ ‖M.pickAnti‖*(M.bandMeanConst * ‖z‖^M.k) :=
  (M.pickAnti.le_opNorm _).trans (mul_le_mul_of_nonneg_left (M.movingMean_le y z) (norm_nonneg _))

lemma offMeanRate_le (y : ℝ) (z : ℂ) :
    ‖M.pickAnti (M.movingMeanRate y z)‖ ≤ ‖M.pickAnti‖*(2*|M.κ| * M.bandMeanConst * (‖z‖^M.k)^2) :=
  (M.pickAnti.le_opNorm _).trans (mul_le_mul_of_nonneg_left (M.movingMeanRate_le y z) (norm_nonneg _))

end Model
end FLRW
