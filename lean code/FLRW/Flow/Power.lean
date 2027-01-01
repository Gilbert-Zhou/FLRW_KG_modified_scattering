import FLRW.ParameterFacts
import FLRW.Spaces
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Pointwise power and the corresponding real L² estimates, including the zero set. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {L : ℝ} {E : Type*} [NormedAddCommGroup E]

theorem Bounded.ae_le {u : Lp E 2 (volume : Measure (Space d))} (h : Bounded u) :
    ∀ᵐ x ∂volume, ‖u x‖ ≤ supNorm u := by
  unfold supNorm
  rw [toReal_eLpNorm]
  exact ae_le_lpNorm_exponent_top h

theorem supNorm_nonneg (u : Lp E 2 (volume : Measure (Space d))) : 0 ≤ supNorm u :=
  ENNReal.toReal_nonneg

namespace Model
variable (M : Model d)

theorem p_pos : 0 < M.p := zero_lt_one.trans M.power

theorem N_cont : Continuous M.N :=
  (continuous_id.abs.rpow_const (fun _ => Or.inr M.k_pos.le)).mul continuous_id

@[simp] theorem N_zero : M.N 0 = 0 := by simp [N]

theorem abs_N (x : ℝ) : |M.N x| = |x| ^ M.p := by
  rw [N,abs_mul,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  nth_rw 1 [show M.p = M.k + 1 by unfold k; ring]
  rw [Real.rpow_add_of_nonneg (abs_nonneg _) M.k_pos.le zero_le_one, Real.rpow_one]

theorem N_deriv (x : ℝ) : HasDerivAt M.N (M.p * |x| ^ M.k) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    have h := (Real.hasDerivAt_rpow_const (x := -x) (Or.inr M.power.le)).comp x
      (hasDerivAt_neg' (x := x))
    rw [mul_neg_one] at h
    have hh := h.neg
    rw [neg_neg] at hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    change M.N y = -((-y)^M.p)
    rw [← abs_of_neg hy,← M.abs_N,abs_of_nonpos,neg_neg]
    exact mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg (abs_nonneg _) _) (le_of_lt hy)
  · rw [abs_zero,Real.zero_rpow M.k_pos.ne',mul_zero,hasDerivAt_iff_tendsto]
    have hc : Continuous (fun y : ℝ => |y| ^ M.k) :=
      continuous_id.abs.rpow_const (fun _ => Or.inr M.k_pos.le)
    have ht := hc.tendsto 0
    rw [abs_zero,Real.zero_rpow M.k_pos.ne'] at ht
    refine ht.congr' (.of_forall fun y => ?_)
    simp only [mul_zero,sub_zero,smul_zero,Real.norm_eq_abs,N,abs_mul,
      abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    by_cases hy : y = 0
    · simp [hy,Real.zero_rpow M.k_pos.ne']
    rw [mul_comm (_ ^ _),inv_mul_cancel_left₀ (abs_ne_zero.mpr hy)]
  · rw [abs_of_pos hx]
    refine (Real.hasDerivAt_rpow_const (x := x) (Or.inr M.power.le)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    change M.N y = y ^ M.p
    exact (abs_of_nonneg (show 0 ≤ M.N y from mul_nonneg
      (rpow_nonneg (abs_nonneg _) _) (le_of_lt hy))).symm.trans
        ((M.abs_N y).trans (by rw [abs_of_pos hy]))

theorem N_lipschitz {x y : ℝ} (hx : |x| ≤ L) (hy : |y| ≤ L) :
    |M.N x - M.N y| ≤ M.p * L ^ M.k * |x-y| := by
  have bound (z : ℝ) (hz : z ∈ Icc (-L) L) : ‖M.p * |z| ^ M.k‖ ≤ M.p * L ^ M.k := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg M.p_pos.le (rpow_nonneg (abs_nonneg _) _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      (abs_le.mpr hz) M.k_pos.le) M.p_pos.le
  simpa only [Real.norm_eq_abs] using (convex_Icc (-L) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (M.N_deriv z).hasDerivWithinAt) bound (abs_le.mp hy) (abs_le.mp hx)

theorem N_bound {x : ℝ} (hx : |x| ≤ L) : |M.N x| ≤ L ^ M.k * |x| := by
  rw [N,abs_mul,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx M.k_pos.le) (abs_nonneg _)

theorem N_mem {u : RField d} (hu : Bounded u) : MemLp (fun x => M.N (u x)) 2 volume := by
  refine ((Lp.memLp u).const_smul ((supNorm u) ^ M.k)).of_le
    (M.N_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [hu.ae_le] with x hx
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (rpow_nonneg (supNorm_nonneg u) _)]
  exact M.N_bound (by simpa only [Real.norm_eq_abs] using hx)

end Model
end FLRW
