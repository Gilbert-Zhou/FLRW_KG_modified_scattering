import FLRW.Line.Second

/-! Optimization of the two Taylor estimates. Passing down to M=0 only
uses continuity of the resulting positive power. -/
noncomputable section
open Real Filter Topology
namespace FLRW
variable {N S q M B E : ℝ}

theorem taylor_optimize_pos (hn : 0 < N) (hs : S * 2 = N * q)
    (hq : 2 < q) (hb : 0 ≤ B) (hm : 0 < M) (he : 0 ≤ E)
    (h : ∀ z > (0:ℝ), z^N * B ≤ 24*M + 12*z^S*√E) :
    B^q ≤ 48^q * M^(q-2) * E := by
  rcases eq_or_lt_of_le hb with h0|hB
  · rw [← h0,Real.zero_rpow (by linarith)]
    positivity
  let z := (48*M/B)^N⁻¹
  have hz : 0 < z := by unfold z; positivity
  have heq : z^N = 48*M/B := by
    unfold z
    rw [← Real.rpow_mul (by positivity : 0 < 48*M/B).le,inv_mul_cancel₀ hn.ne',rpow_one]
  have hh := h z hz
  rw [heq,div_mul_cancel₀ _ hB.ne'] at hh
  have hk : M ≤ z^S*√E := by linarith
  have hm' := pow_le_pow_left₀ hm.le hk 2
  rw [mul_pow,sq_sqrt he,← rpow_mul_natCast hz.le,Nat.cast_ofNat,hs,
    Real.rpow_mul hz.le,heq,Real.div_rpow (by positivity) hb,
    Real.mul_rpow (by norm_num) hm.le] at hm'
  rw [Real.rpow_sub hm,Real.rpow_two]
  field_simp at hm' ⊢
  linarith

theorem taylor_optimize (hn : 0 < N) (hs : S * 2 = N * q)
    (hq : 2 < q) (hb : 0 ≤ B) (hm : 0 ≤ M) (he : 0 ≤ E)
    (h : ∀ z > (0:ℝ), z^N * B ≤ 24*M + 12*z^S*√E) :
    B^q ≤ 48^q * M^(q-2) * E := by
  have hc : Continuous (fun y : ℝ => 48^q * y^(q-2) * E) :=
    (continuous_const.mul (continuous_id.rpow_const
      (fun _ => Or.inr (sub_pos.mpr hq).le))).mul continuous_const
  refine ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi M) (x := M)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change M < y at hy
  apply taylor_optimize_pos hn hs hq hb (hm.trans_lt hy) he
  intro z hz
  exact (h z hz).trans (by linarith)

end FLRW
