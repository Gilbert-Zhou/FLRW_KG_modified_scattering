import FLRW.Smoothing.Symbol
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Smoothing
variable {d : ℕ} {ε s r : ℝ} {u : CField d}

lemma heat_bound (hu : InH s r u) (ε : ℝ) :
    HBound s r (heat ε u) (hNorm s r u) := by
  suffices HBound s r (heat ε u) (1*hNorm s r u) by simpa only [one_mul] using this
  apply hBound_of_fourier hu zero_le_one
  filter_upwards [heat_le ε u] with ξ hx
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left hx (weight_pos _ _ _).le

lemma poly_decay (hs : 0 ≤ s) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → x^s * exp (-a*x) ≤ C := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s a ha
  obtain ⟨A,hA⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max 1 ((max 1 A)^s),le_trans zero_le_one (le_max_left _ _),?_⟩
  intro x hx
  rcases le_total A x with h | h
  · exact (hA x h).le.trans (le_max_left _ _)
  have hx0 := zero_lt_one.trans_le hx
  refine le_trans ?_ (le_max_right _ _)
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ x^s) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx0.le))).trans
    (rpow_le_rpow hx0.le (h.trans (le_max_right _ _)) hs)

lemma symbol_high (he : 0 < ε) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Space d, weight s 0 ξ * ‖symbol ε ξ‖ ≤ C := by
  obtain ⟨C,hc,hC⟩ := poly_decay (show 0 ≤ s/2 by positivity)
    (show 0 < ε^2/2 by positivity)
  refine ⟨C * exp (ε^2/2),by positivity,?_⟩
  intro ξ
  have ht := hC (bracket ξ ^ 2) (one_le_pow₀ (one_le_bracket _))
  rw [← rpow_two,← rpow_mul (bracket_pos _).le,show 2*(s/2) = s by ring,
    rpow_two,bracket_sq] at ht
  rw [weight_noLog,symbol,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact le_trans (le_of_eq (by rw [mul_assoc,← exp_add]; congr 2; ring))
    (mul_le_mul_of_nonneg_right ht (exp_pos _).le)

theorem heat_high (he : 0 < ε) (hs : 0 ≤ s) (u : CField d) : InH s 0 (heat ε u) := by
  obtain ⟨C,hc,hC⟩ := symbol_high (d := d) he hs
  refine (hBound_of_fourier (b := s) (q := 0) (f := heat ε u) (inH_basic u) hc ?_).1
  filter_upwards [heat_ft ε u] with ξ hx
  rw [hx,norm_mul,← mul_assoc,weight_basic,one_mul]
  exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)

end FLRW.Smoothing
