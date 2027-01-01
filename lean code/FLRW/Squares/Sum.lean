import FLRW.Squares.Density

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}

namespace SquarePartition.WeightBound

lemma point (h : P.WeightBound s r C) (j : ℕ) (u : CField d) (ξ : Space d) :
    P.density s r u j ξ ≤ C^2*hDensity s r u ξ*P.symbol j ξ^2 ∧
    hDensity s r u ξ*P.symbol j ξ^2 ≤ C^2*P.density s r u j ξ := by
  by_cases hz : P.symbol j ξ = 0
  · simp [density,hz]
  obtain ⟨hl,hr⟩ := h.compare j ξ hz
  have hl' := pow_le_pow_left₀ (bandWeight_pos s r j).le hl 2
  have hr' := pow_le_pow_left₀ (weight_pos s r ξ).le hr 2
  have hm : 0 ≤ P.symbol j ξ^2*‖FT u ξ‖^2 := by positivity
  unfold density hDensity
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right hl' hm],
    by linarith only [mul_le_mul_of_nonneg_right hr' hm]⟩

theorem upper (h : P.WeightBound s r C) (hu : InH s r u) :
    Summable (P.full s r u) ∧ ∑' j, P.full s r u j ≤ C^2*hNorm s r u^2 := by
  refine (P.series s r u).upper hu ?_
  intro t
  filter_upwards with ξ
  refine (Finset.sum_le_sum fun j (_ : j ∈ t) => (h.point j u ξ).1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hDensity_nonneg _ _ _ _)) (P.mass_le t ξ)

theorem lower (h : P.WeightBound s r C) (hu : Summable (P.full s r u)) :
    InH s r u ∧ hNorm s r u^2 ≤ (2*C^2) * ∑' j, P.full s r u j := by
  refine (P.series s r u).lower (by positivity) hu ?_
  filter_upwards with ξ
  have ht : Tendsto (fun t : Finset ℕ => ∑ j ∈ t, P.symbol j ξ^2) atTop (𝓝 1) := P.squares ξ
  obtain ⟨t,ht'⟩ := (ht.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).exists
  change 1/2 < ∑ j ∈ t, P.symbol j ξ^2 at ht'
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ t) => (h.point j u ξ).2)
  rw [← Finset.mul_sum,← Finset.mul_sum] at hh
  exact ⟨t,by linarith only [hh,mul_le_mul_of_nonneg_left ht'.le (hDensity_nonneg s r u ξ)]⟩

end SquarePartition.WeightBound
end FLRW
