import FLRW.Line.Increment

/-! First derivative interpolation via Taylor's formula on a line. -/
noncomputable section
open Real MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {i : Fin d} {f g b : Space d → E} {M : ℝ}

theorem LineDeriv.remainder (h : LineDeriv i f g) (hg : Continuous g) (x : Space d) (z : ℝ) :
    (∫ t in (0:ℝ)..z, g (x + t • axis i) - g x) = f (x+z • axis i) - f x - z • g x := by
  have hc : Continuous (fun t : ℝ => g (x+t • axis i)) :=
    hg.comp (continuous_const.add (continuous_id.smul continuous_const))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    h.ftc hg,intervalIntegral.integral_const,sub_zero]

theorem LineDeriv.norm_bound (h : LineDeriv i f g) (hg : Continuous g)
    (hf : ∀ x, ‖f x‖ ≤ M) (x : Space d) {z : ℝ} (hz : 0 < z) :
    z * ‖g x‖ ≤ 2*M + ‖∫ t in (0:ℝ)..z, g (x + t • axis i) - g x‖ := by
  have he := norm_sub_le (f (x+z • axis i) - f x) (f (x+z • axis i) - f x - z • g x)
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hz] at he
  rw [h.remainder hg]
  exact he.trans (add_le_add_left
    ((norm_sub_le _ _).trans ((add_le_add (hf _) (hf _)).trans_eq (two_mul _).symm)) _)

theorem LineDeriv.interpolate [MeasurableSpace E] [BorelSpace E]
    (h : LineDeriv i f g) (hg : Continuous g) (h' : LineDeriv i g b)
    (hb : Continuous b) (hf : ∀ x, ‖f x‖ ≤ M)
    {x : Space d} (hx : dirMax i (fun w => ENNReal.ofReal ‖b w‖) x < ⊤) :
    ‖g x‖^2 ≤ 16*M * maxAlong i b x := by
  have hm := (norm_nonneg _).trans (hf x)
  have hl := maxAlong_nonneg i b x
  have he (z : ℝ) (hz : 0 < z) :
      z * ‖g x‖ ≤ 2*M + 2*z*maxAlong i b x*z := by
    refine (h.norm_bound hg hf x hz).trans (add_le_add (le_refl _) ?_)
    have hc (t : ℝ) (ht : t ∈ uIoc 0 z) :
        ‖g (x+t • axis i) - g x‖ ≤ 2*z*maxAlong i b x := by
      rw [uIoc_of_le hz.le] at ht
      refine (h'.increment hb hx t).trans ?_
      rw [abs_of_pos ht.1]
      gcongr
      exact ht.2
    simpa only [sub_zero,abs_of_pos hz] using
      intervalIntegral.norm_integral_le_of_norm_le_const hc
  by_cases hn : ‖g x‖ = 0
  · rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  rcases eq_or_lt_of_le hl with h0|hpos
  · have hy := he ((2*M+1)/‖g x‖) (by positivity)
    rw [← h0,mul_zero,zero_mul,add_zero,div_mul_cancel₀ _ hn] at hy
    linarith
  have hy := he (‖g x‖/(4*maxAlong i b x)) (by positivity)
  field_simp at hy
  nlinarith

end FLRW
