import FLRW.Flow.Harmonic

/-! Reflection kills the sine part. The first quarter of the cosine
integral has the paper's normalization and strictly positive sign. -/
noncomputable section
open Real Set MeasureTheory
namespace FLRW.Model
variable {d : ℕ} (M : Model d)

theorem firstHarmonic_reflect {t : ℝ} (ht : t ∈ Icc 0 (π/2)) :
    M.firstHarmonic 1 (-t) + M.firstHarmonic 1 t = (2:ℂ) * ↑(cos t ^ (M.p+1)) := by
  have hc := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
  have h : cos t ^ (M.p+1) = (cos t)^M.k * cos t * cos t := by
    conv_lhs => rw [show M.p+1 = M.k+1+1 by unfold k; ring]
    rw [rpow_add_of_nonneg hc (add_nonneg M.k_pos.le zero_le_one) zero_le_one,
      rpow_add_of_nonneg hc M.k_pos.le zero_le_one,rpow_one]
  simp only [firstHarmonic,neg_neg,mul_one,phasor_eq,Real.cos_neg,Real.sin_neg,
    Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.neg_im,Complex.ofReal_im,neg_zero,add_zero,
    N,abs_of_nonneg hc,h,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem half_harmonic :
    (∫ t in (0:ℝ)..π, M.firstHarmonic 1 t) = (2:ℂ) * ↑M.quarterIntegral := by
  let f := M.firstHarmonic 1
  have hp : Function.Periodic f π := M.firstHarmonic_pi 1
  have hc : Continuous f := M.firstHarmonic_cont 1
  have he := hp.intervalIntegral_add_eq 0 (-(π/2))
  rw [zero_add,show -(π/2)+π = π/2 by ring] at he
  refine he.trans ?_
  have hr := intervalIntegral.integral_comp_neg (a := 0) (b := π/2) f
  have hc' : Continuous (fun x => f (-x)) := hc.comp continuous_neg
  rw [neg_zero] at hr
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
    (hc.intervalIntegrable 0 _),← hr,
    ← intervalIntegral.integral_add (hc'.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),quarterIntegral,← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by positivity : (0:ℝ) ≤ π/2)]
  exact fun _ ht => M.firstHarmonic_reflect ht

theorem full_harmonic :
    (∫ t in (0:ℝ)..2*π, M.firstHarmonic 1 t) = (4:ℂ) * ↑M.quarterIntegral := by
  have h := (M.firstHarmonic_pi 1).intervalIntegral_add_eq_add 0 π
    (fun a b => (M.firstHarmonic_cont 1).intervalIntegrable a b)
  rw [zero_add,M.half_harmonic] at h
  rw [two_mul,h]
  ring

theorem firstHarmonic_integral (z : ℂ) :
    (∫ t in (0:ℝ)..2*π, M.firstHarmonic z t) =
      M.polarPower z * (4 * ↑M.quarterIntegral) := by
  have hp : Function.Periodic (M.firstHarmonic 1) (2*π) := by
    simpa only [two_smul,two_mul] using (M.firstHarmonic_pi 1).nsmul 2
  have he := hp.intervalIntegral_add_eq z.arg 0
  rw [zero_add,M.full_harmonic] at he
  conv_lhs =>
    arg 1
    ext t
    rw [M.firstHarmonic_shift z]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right,zero_add,
    add_comm (2*π),he]

end FLRW.Model
