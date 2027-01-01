import FLRW.Squares.Weight

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}

namespace SquarePartition
variable (P : SquarePartition d)

lemma support_ratio : ∃ K : ℝ, 0 < K ∧ ∀ j ξ, P.symbol j ξ ≠ 0 →
    bracket ξ ≤ K*freq j ∧ freq j ≤ K*bracket ξ := by
  obtain ⟨R,hR⟩ := P.low.isCompact.exists_bound_of_continuousOn
    (continuousOn_id : ContinuousOn (fun ξ : Space d => ξ) _)
  let K := max (1+R) 3
  have hk : 3 ≤ K := le_max_right _ _
  refine ⟨K,by linarith,?_⟩
  intro j ξ hx
  have hm : ξ ∈ tsupport (P.symbol j) :=
    Classical.byContradiction fun hh => hx (image_eq_zero_of_notMem_tsupport hh)
  have hb := one_le_bracket ξ
  have hn := bracket_le_add ξ
  have hf := freq_one j
  have h1 := mul_le_mul_of_nonneg_right hk (bracket_pos ξ).le
  have h2 := mul_le_mul_of_nonneg_right hk (freq_pos j).le
  cases j with
  | zero =>
    rw [freq_zero,mul_one]
    exact ⟨hn.trans ((add_le_add le_rfl (hR _ hm)).trans (le_max_left _ _)),by linarith⟩
  | succ j =>
    obtain ⟨hx,hy⟩ := P.annulus _ (Nat.succ_pos _) hm
    exact ⟨by linarith,by linarith [norm_le_bracket ξ]⟩

structure WeightBound (P : SquarePartition d) (s r C : ℝ) : Prop where
  pos : 0 < C
  compare : ∀ j ξ, P.symbol j ξ ≠ 0 →
    bandWeight s r j ≤ C*weight s r ξ ∧ weight s r ξ ≤ C*bandWeight s r j

theorem weights (s r : ℝ) : ∃ C, P.WeightBound s r C := by
  obtain ⟨K,hk,h⟩ := P.support_ratio
  obtain ⟨C,hc,hC⟩ := Dyadic.W_local s r hk
  refine ⟨C,hc,?_⟩
  intro j ξ hx
  obtain ⟨hl,hr⟩ := h _ _ hx
  exact ⟨hC _ _ (one_le_bracket ξ) (freq_one j) hr hl,hC _ _ (freq_one j) (one_le_bracket ξ) hl hr⟩

end SquarePartition
end FLRW
