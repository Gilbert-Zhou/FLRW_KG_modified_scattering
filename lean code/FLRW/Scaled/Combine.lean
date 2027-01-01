import FLRW.Scaled.Balance

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {B α ρ μ r' ξ₀ T₀ Z : ℝ} {ξ : Space d} {p : Path d} {f : Amplitude d}

lemma approximation_band (hs : 1 < s) (hη : 0 < η) (hB : 2 ≤ B)
    (ho : M.paraOrder ≤ B*(η/2)) (he : 0 < ε) (he₁ : 1 ≤ s-ε)
    (he₂ : ε ≤ η/2) (he₃ : s+3*ε ≤ S)
    (hc : 0 < C) (hk : 0 < K) (hd : 0 < D) (hδ : 0 ≤ δ) (hy : 1 ≤ y)
    (h1 : ‖P.project j (a y)‖ ≤ C*(1+y)*‖P.project j (a 0)‖ +
      C*(1+y)^M.paraOrder*M.bandTail s η δ j)
    (h2 : ‖P.project j (f y)‖ ≤ D*y^S*freq j^(-S))
    (h3 : ‖a y-f y‖ ≤ K*y^(-(B*(s+η)))) :
    ‖P.project j (a y-f y)‖ ≤ (2*C)*y^(s-ε)*‖P.project j (a 0)‖ +
      (K+C*δ^M.p*2^M.paraOrder+D)*y^(s-ε)*freq j^(-(s+ε)) := by
  have hy' := zero_lt_one.trans_le hy
  have hn := freq_pos j
  have hz : 0 ≤ (2*C)*y^(s-ε)*‖P.project j (a 0)‖ := by positivity
  have hD : 0 ≤ D*y^(s-ε)*freq j^(-(s+ε)) := by positivity
  have hK : 0 ≤ K*y^(s-ε)*freq j^(-(s+ε)) := by positivity
  have hc' : 0 ≤ C*δ^M.p*2^M.paraOrder*y^(s-ε)*freq j^(-(s+ε)) := by positivity
  rcases le_total (freq j) (y^B) with hx|hx
  · have hL := (P.project_norm_le j _).trans (h3.trans (mul_le_mul_of_nonneg_left
      (low_balance hy (freq_one _) hx (by linarith) (by linarith : 0 < s)
        he (by linarith) (by linarith : ε ≤ η)) hk.le))
    linarith only [hL,hD,hc',hz]
  have ht := (show 1+y ≤ 2*y by linarith).trans
    (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hy he₁) two_pos.le)
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc.le)
    (norm_nonneg (P.project j (a 0)))
  have hb := mul_le_mul_of_nonneg_left (margin_balance hy hx ho he₂ hη (by linarith : ε ≤ s))
    (show 0 ≤ C*δ^M.p by positivity)
  have hh := mul_le_mul_of_nonneg_left (high_balance hy hx hB he₃ he) hd.le
  rw [P.project_sub]
  unfold bandTail at h1
  linarith only [h1,h2,hh,ha,hb,hK,norm_sub_le (P.project j (a y)) (P.project j (f y))]

lemma major_approximation (r : ℝ)
    (h : ∀ j, 1 ≤ j → ‖P.project j u‖ ≤ C*‖P.project j v‖ + D*freq j^(-(s+ε))) :
    BandMajor s r r ε r C D (bands P u) (bands P v) := by
  intro j hj
  rw [bandValue,bandValue,bands,bands,← weighted_margin s ε r j]
  refine (mul_le_mul_of_nonneg_left (h j hj) (bandWeight_pos _ _ _).le).trans_eq ?_
  ring

end FLRW.Model
