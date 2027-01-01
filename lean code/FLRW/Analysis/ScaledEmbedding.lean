import FLRW.Analysis.LowPass
import FLRW.Analysis.Bernstein
import FLRW.Bands

/-! Scale-invariant Sobolev embedding obtained by summing increments of
sharp Fourier ball projections. The cutoffs in the terminal space are separate. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace FLRW
variable {d : ℕ} {q R s A B r : ℝ} {f : CField d}

theorem QBound.geometric {v : ℕ → CField d} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (h : Tendsto v atTop (𝓝 f)) (h0 : QBound q (v 0) A)
    (hd : ∀ n : ℕ, QBound q (v (n+1)-v n) (B*r^n)) :
    QBound q f (A+B/(1-r)) := by
  have hB : 0 ≤ B := by simpa only [pow_zero,mul_one] using (hd 0).nonneg
  have hp := sub_pos.mpr hr'
  have hu : ∀ n : ℕ, QBound q (v n) (A + B/(1-r) * (1-r^n)) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hh := ih.add (hd n) hq
      rw [add_sub_cancel] at hh
      refine hh.mono (le_of_eq ?_)
      rw [pow_succ]
      field_simp
      ring
  exact QBound.of_limit h (fun n => (hu n).mono (add_le_add_right
    (mul_le_of_le_one_right (div_nonneg hB hp.le) (by simp [pow_nonneg hr])) _))

@[simp] theorem freq_zero : freq 0 = 1 := by simp [freq]

theorem freq_pos (n : ℕ) : 0 < freq n := by unfold freq; positivity

theorem freq_succ (n : ℕ) : freq (n+1) = freq n * 2 := by simp only [freq,pow_succ]

theorem freq_rpow (n : ℕ) (b : ℝ) : freq n ^ b = ((2:ℝ)^b)^n := by
  rw [freq,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

def sobolevFactor (d : ℕ) (s q : ℝ) := bernsteinFactor d q +
  bernsteinFactor d q * 2 ^ dimensionLoss d q / (1-2^(dimensionLoss d q-s))

theorem sobolevFactor_nonneg (hs : dimensionLoss d q < s) : 0 ≤ sobolevFactor d s q := by
  have hr := sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (sub_neg.mpr hs))
  have hb := bernsteinFactor_nonneg d q
  unfold sobolevFactor
  positivity

theorem scaled_embedding (hq : 2 ≤ q) (hs : dimensionLoss d q < s)
    (hR : 0 < R) (hf : ‖f‖ ≤ A)
    (ht : ∀ n : ℕ, ‖f-lowPass (R*freq n) f‖ ≤ freq n ^ (-s) * A) :
    QBound q f (sobolevFactor d s q * R ^ dimensionLoss d q * A) := by
  let b := dimensionLoss d q
  let v := fun n => lowPass (R*freq n) f
  have hA := (norm_nonneg _).trans hf
  have hb := bernsteinFactor_nonneg d q
  have hpos : 0 < s := lt_of_le_of_lt (dimensionLoss_nonneg d hq) hs
  have hv : Tendsto v atTop (𝓝 f) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht0 := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2:ℝ)^(-s) by positivity)
      (rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (neg_neg_of_pos hpos))
    have hh := ht0.mul_const A
    rw [zero_mul] at hh
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
    rw [norm_sub_rev,← freq_rpow]
    exact ht n
  have h0 : QBound q (v 0) (bernsteinFactor d q * R^b * A) := by
    unfold v
    rw [freq_zero,mul_one]
    exact ((lowPass_inBall R f).bernstein hR.le hq).mono
      (mul_le_mul_of_nonneg_left ((lowPass_norm _ _).trans hf) (by positivity))
  have hd (n : ℕ) : QBound q (v (n+1)-v n)
      (bernsteinFactor d q * 2^b * R^b * A * ((2:ℝ)^(b-s))^n) := by
    have hfr := freq_pos n
    have hn : R*freq n ≤ R*freq (n+1) := by
      rw [freq_succ,← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by norm_num)
    have h := lowPass_diff hn f
    have hp := mul_pos hR (freq_pos (n+1))
    refine (h.1.bernstein hp.le hq).mono ?_
    · refine (mul_le_mul_of_nonneg_left (h.2.trans (ht n)) (by positivity :
        0 ≤ bernsteinFactor d q * (R*freq (n+1)) ^ b)).trans_eq ?_
      change bernsteinFactor d q * (R*freq (n+1))^b * _ = _
      rw [freq_succ,Real.mul_rpow hR.le (by positivity),Real.mul_rpow hfr.le (by norm_num),
        ← freq_rpow,rpow_sub hfr,rpow_neg hfr.le]
      ring
  have h := QBound.geometric (by linarith : 1 ≤ q) (by positivity : 0 ≤ (2:ℝ)^(b-s))
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hs)) hv h0 hd
  refine h.mono (le_of_eq ?_)
  unfold sobolevFactor b
  ring

end FLRW
