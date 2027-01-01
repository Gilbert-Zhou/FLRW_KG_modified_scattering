import FLRW.Embedding
import FLRW.Quadratic
import Mathlib.Analysis.MeanInequalities

/-! The interpolation inequality (eq:interpol) with constant one. -/
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace FLRW

variable {d : ℕ} {s r b q : ℝ} {f : CField d}

theorem hNorm_weighted_sq (hf : InH s r f) :
    hNorm s r f ^ 2 = ∫ ξ, ‖weighted s r f ξ‖ ^ 2 := by
  simpa only [hDensity_eq] using hNorm_sq hf

theorem InH.integrable_sq (hf : InH s r f) :
    Integrable (fun ξ => ‖weighted s r f ξ‖ ^ 2) volume :=
  (MemLp.norm hf).integrable_sq

private theorem power_interp {x c u s r : ℝ} (hx : 0 < x) (hc : 0 < c) (hu : 0 ≤ u)
    (hs : 0 < s) (hr : r ∈ Icc 0 s) :
    (c ^ (r/s))^2 * (x^r * u)^2 ≤
      (1-r/s) * u^2 + (r/s*c^2) * (x^s * u)^2 := by
  let t := r / s
  have ht : 0 ≤ t := div_nonneg hr.1 hs.le
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hs).mpr hr.2)
  have hw : 1 - t + t = 1 := sub_add_cancel _ _
  have hxu : (x^s)^t = x^r := by
    rw [← Real.rpow_mul hx.le, show s * t = r from mul_div_cancel₀ _ hs.ne']
  have hu' : u^(1-t) * u^t = u := by
    rw [← Real.rpow_add_of_nonneg hu ht' ht, hw, Real.rpow_one]
  have h := Real.geom_mean_le_arith_mean2_weighted ht' ht (sq_nonneg u)
    (sq_nonneg (c * (x^s * u))) hw
  have hsq (z w : ℝ) (hz : 0 ≤ z) : (z^2)^w = (z^w)^2 := by
    rw [← Real.rpow_natCast_mul hz, ← Real.rpow_mul_natCast hz, mul_comm]
  have hx' : 0 < x ^ s := Real.rpow_pos_of_pos hx s
  rw [hsq _ _ hu, hsq _ _ (by positivity : 0 ≤ c * (x^s * u)),
    Real.mul_rpow hc.le (by positivity), Real.mul_rpow hx'.le hu, hxu] at h
  calc
    _ = (u^(1-t))^2 * (c^t * (x^r * u^t))^2 := by
      change (c ^ t)^2 * (x^r * u)^2 = _
      have e : c^t * (x^r * u) = u^(1-t) * (c^t * (x^r * u^t)) := by
        calc
          _ = c^t * x^r * (u^(1-t) * u^t) := by rw [hu']; ring
          _ = _ := by ring
      rw [← mul_pow, e, mul_pow]
    _ ≤ _ := h
    _ = _ := by unfold t; ring

theorem norm_weighted (s r : ℝ) (f : CField d) (ξ : Space d) :
    ‖weighted s r f ξ‖ = weight s r ξ * ‖FT f ξ‖ := by
  rw [weighted, norm_smul, Real.norm_eq_abs, abs_of_pos (weight_pos _ _ _)]

theorem hInterpolation (hf : InH s 0 f) (hs : 0 < s) (hr : r ∈ Icc 0 s) :
    hNorm r 0 f ≤ ‖f‖ ^ (1 - r/s) * hNorm s 0 f ^ (r/s) := by
  by_cases hz : f = 0
  · subst f
    simp only [hNorm_zero, norm_zero]
    positivity
  have h0 : 0 < ‖f‖ := norm_pos_iff.mpr hz
  have h1 : 0 < hNorm s 0 f := h0.trans_le (norm_le_hNorm hf hs.le)
  let c := ‖f‖ / hNorm s 0 f
  have hc : 0 < c := div_pos h0 h1
  have hr' := hf.mono hr.2 le_rfl
  have hl := inH_basic f
  have hcmp (ξ : Space d) :
      (c^(r/s))^2 * ‖weighted r 0 f ξ‖^2 ≤
        (1-r/s) * ‖weighted 0 0 f ξ‖^2 + (r/s*c^2) * ‖weighted s 0 f ξ‖^2 := by
    rw [norm_weighted, norm_weighted, norm_weighted, weight_basic, one_mul,
      weight_noLog, weight_noLog]
    exact power_interp (bracket_pos ξ) hc (norm_nonneg (FT f ξ)) hs hr
  have hL := hl.integrable_sq.const_mul (1-r/s)
  have hR := hf.integrable_sq.const_mul (r/s*c^2)
  have hineq := integral_mono (hr'.integrable_sq.const_mul ((c^(r/s))^2))
    (hL.add hR) hcmp
  simp only [Pi.add_apply] at hineq
  rw [integral_add hL hR, integral_const_mul, integral_const_mul, integral_const_mul,
    ← hNorm_weighted_sq hr', ← hNorm_weighted_sq hl, ← hNorm_weighted_sq hf, hNorm_basic] at hineq
  have he : c * hNorm s 0 f = ‖f‖ := div_mul_cancel₀ _ h1.ne'
  have hbound : c^(r/s) * hNorm r 0 f ≤ ‖f‖ := by
    apply le_of_sq_le_sq _ h0.le
    rw [mul_pow]
    refine hineq.trans_eq ?_
    rw [mul_assoc (r/s), ← mul_pow c, he]
    ring
  have hfact : c^(r/s) * (‖f‖ ^ (1 - r/s) * hNorm s 0 f ^ (r/s)) = ‖f‖ := by
    unfold c
    rw [Real.div_rpow h0.le h1.le, Real.rpow_sub h0, Real.rpow_one]
    have h2 := Real.rpow_pos_of_pos h0 (r/s)
    have h3 := Real.rpow_pos_of_pos h1 (r/s)
    field_simp
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hc (r/s))).mp
    (hbound.trans_eq hfact.symm)

end FLRW
