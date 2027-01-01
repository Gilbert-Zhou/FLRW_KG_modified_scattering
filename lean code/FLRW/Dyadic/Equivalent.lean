import FLRW.Dyadic.Damp

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Dyadic
variable {d : ℕ} {a s r : ℝ}

def cost (s r a : ℝ) (u : CField d) (j : ℕ) := part s r a j u ^ 2
def density (s r a : ℝ) (u : CField d) (j : ℕ) (ξ : Space d) :=
  item s r a j (bracket ξ) ^ 2 * ‖FT u ξ‖^2

lemma series (s r a : ℝ) (u : CField d) :
    SpectralSeries (cost s r a u) (density s r a u) := by
  have he (j : ℕ) : density s r a u j =ᵐ[volume]
      fun ξ => bandWeight s r j ^ 2 * ‖damp a j u ξ‖ ^ 2 := by
    filter_upwards [damp_norm_ae a j u] with ξ hx
    simp only [density,item,hx,mul_pow,mul_assoc]
  refine ⟨fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _),fun j =>
    ((lp_sq_integrable _).const_mul _).congr (he j).symm,?_⟩
  intro j
  rw [integral_congr_ae (he j),integral_const_mul,← lp_two_sq,cost,part,mul_pow]

lemma low_one (hs : 0 < s) (ha : s < a) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∃ j, W s r x ≤ C * item s r a j x := by
  obtain ⟨C,hC,h⟩ := upper ha r
  have ha0 := hs.trans ha
  refine ⟨C*2^a,by positivity,?_⟩
  intro x hx
  obtain ⟨j,hj,hj'⟩ := dyadic_index hx
  have he : x/freq j ≤ 2 := by
    rw [div_le_iff₀ (freq_pos _),mul_comm]
    exact hj'.le.trans_eq (freq_succ _)
  refine ⟨j,?_⟩
  rw [item,cut_full ha0.le hj,mul_one]
  have h1 := zero_lt_one.trans_le hx
  exact (h _ _ (freq_one j) hj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (div_nonneg h1.le (freq_pos _).le) he ha0.le)
      hC.le) (bandWeight_pos s r j).le)

theorem upper_bound (d : ℕ) (hs : 0 < s) (ha : s < a) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CField d, InH s r u →
      Summable (cost s r a u) ∧ ∑' j, cost s r a u j ≤ C * hNorm s r u ^ 2 := by
  obtain ⟨C,hC,h⟩ := squares_upper hs ha r
  refine ⟨C,hC,?_⟩
  intro u hu
  apply (series s r a u).upper hu
  intro t
  filter_upwards with ξ
  simp only [density,hDensity,← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ (one_le_bracket ξ) t) (sq_nonneg _)

theorem lower_bound (d : ℕ) (hs : 0 < s) (ha : s < a) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CField d, Summable (cost s r a u) →
      InH s r u ∧ hNorm s r u ^ 2 ≤ C * ∑' j, cost s r a u j := by
  obtain ⟨C,hC,h⟩ := low_one hs ha r
  refine ⟨C^2,by positivity,?_⟩
  intro u hu
  apply (series s r a u).lower (sq_nonneg _) hu
  filter_upwards with ξ
  obtain ⟨j,hj⟩ := h _ (one_le_bracket ξ)
  refine ⟨{j},?_⟩
  have he := pow_le_pow_left₀ (W_pos (one_le_bracket ξ) _ _).le hj 2
  rw [mul_pow] at he
  rw [Finset.sum_singleton,hDensity,density,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

end FLRW.Dyadic
