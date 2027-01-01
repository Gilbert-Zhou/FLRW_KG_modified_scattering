import FLRW.Scaled.Approximation

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {B α ρ μ r' ξ₀ T₀ Z : ℝ} {ξ : Space d} {p : Path d} {f : Amplitude d}

lemma project_high (h : P.WeightBound S 0 C) (hj : 1 ≤ j) (hu : InH S 0 u) :
    ‖P.project j u‖ ≤ C*hNorm S 0 u*freq j^(-S) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hf := (h.decompose hu).1
  have hw : bandValue S 0 (bands P u) (n+1) ≤ bandNorm S 0 (bands P u) := by
    apply le_of_sq_le_sq _ (bandNorm_nonneg _ _ _)
    rw [bandValue_sq,bandNorm_sq]
    exact Summable.le_tsum hf n (fun _ _ => bandTerm_nonneg _ _ _ _)
  have hh := hw.trans (h.bands_bound hu)
  rw [bandValue,bandWeight,rpow_zero,mul_one,bands,mul_comm] at hh
  rw [rpow_neg (freq_pos _).le,← div_eq_mul_inv]
  exact (le_div_iff₀ (rpow_pos_of_pos (freq_pos _) _)).mpr hh

/-- On a band above the threshold n = y^B, trade excess derivatives for
both an exponent below s in time and a summable margin in frequency. -/
lemma high_balance (hy : 1 ≤ y) (hn : y^B ≤ x) (hB : 2 ≤ B)
    (hs : s+3*ε ≤ S) (he : 0 < ε) :
    y^S*x^(-S) ≤ y^(s-ε)*x^(-(s+ε)) := by
  have hy' := zero_lt_one.trans_le hy
  have hx := (rpow_pos_of_pos hy' B).trans_le hn
  have h1 : y^(S-(s-ε)) ≤ x^(S-(s+ε)) := by
    have hl : S-(s-ε) ≤ B*(S-(s+ε)) := by
      linarith only [hs,mul_le_mul_of_nonneg_right hB (show 0 ≤ S-(s+ε) by linarith)]
    refine (rpow_le_rpow_of_exponent_le hy hl).trans ?_
    rw [rpow_mul hy'.le]
    exact rpow_le_rpow (by positivity) hn (by linarith)
  rw [rpow_sub hy',rpow_sub hx,div_le_div_iff₀ (by positivity) (by positivity)] at h1
  rw [rpow_neg hx.le,rpow_neg hx.le,← div_eq_mul_inv,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rwa [mul_comm (x^S)] at h1

lemma margin_balance (hy : 1 ≤ y) (hn : y^B ≤ x)
    (hB : M.paraOrder ≤ B*(η/2)) (he : ε ≤ η/2) (hη : 0 < η) (hs : ε ≤ s) :
    (1+y)^M.paraOrder*x^(-(s+η)) ≤
      2^M.paraOrder*(y^(s-ε)*x^(-(s+ε))) := by
  have hy' := zero_lt_one.trans_le hy
  have hx := (rpow_pos_of_pos hy' B).trans_le hn
  have h1 : y^M.paraOrder ≤ x^(η-ε) := by
    have hb := nonneg_of_mul_nonneg_left (M.paraOrder_pos.le.trans hB) (half_pos hη)
    refine (rpow_le_rpow_of_exponent_le hy (show M.paraOrder ≤ B*(η-ε) from
      hB.trans (mul_le_mul_of_nonneg_left (by linarith) hb))).trans ?_
    rw [rpow_mul hy'.le]
    exact rpow_le_rpow (by positivity) hn (by linarith)
  have h2 := rpow_le_rpow (show 0 ≤ 1+y by positivity)
    (show 1+y ≤ 2*y by linarith) M.paraOrder_pos.le
  rw [mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hy'.le] at h2
  refine (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h1
    (by positivity))) (rpow_nonneg hx.le (-(s+η)))).trans ?_
  rw [mul_assoc,← rpow_add hx,show η-ε+ -(s+η) = -(s+ε) by ring]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
    (one_le_rpow hy (sub_nonneg.mpr hs))) (by positivity)

lemma low_balance (hy : 1 ≤ y) (hx : 1 ≤ x) (hn : x ≤ y^B) (hb : 0 < B)
    (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ s) (hη : ε ≤ η) :
    y^(-(B*(s+η))) ≤ y^(s-ε)*x^(-(s+ε)) := by
  have hy' := zero_lt_one.trans_le hy
  have h1 : x^(s+ε) ≤ y^(B*(s+η)) := by
    refine (rpow_le_rpow (zero_le_one.trans hx) hn (by positivity : 0 ≤ s+ε)).trans ?_
    rw [← rpow_mul hy'.le]
    exact rpow_le_rpow_of_exponent_le hy (mul_le_mul_of_nonneg_left (by linarith) hb.le)
  rw [rpow_neg hy'.le,rpow_neg (zero_le_one.trans hx)]
  exact (inv_anti₀ (by have := zero_lt_one.trans_le hx; positivity) h1).trans (le_mul_of_one_le_left (by positivity)
      (one_le_rpow hy (sub_nonneg.mpr he')))

end FLRW.Model
