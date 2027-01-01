import FLRW.Squares.Tail

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}

namespace Squares
variable {f g e : ℕ → ℝ} {F G : ℕ → ℕ → ℝ} {X : Type*} {l : Filter X}

lemma sum_closed {H : X → ℕ → ℝ} [l.NeBot] (hn : ∀ j, 0 ≤ f j)
    (ht : ∀ j, Tendsto (fun x => H x j) l (𝓝 (f j)))
    (hh : ∀ᶠ x in l, (∀ j, 0 ≤ H x j) ∧ Summable (H x) ∧ (∑' j, H x j) ≤ C) :
    Summable f ∧ (∑' j, f j) ≤ C := by
  have hb (t : Finset ℕ) : ∑ j ∈ t, f j ≤ C := by
    apply le_of_tendsto (tendsto_finsetSum t fun j _ => ht j)
    filter_upwards [hh] with x h
    exact (h.2.1.sum_le_tsum t fun j _ => h.1 j).trans h.2.2
  exact ⟨summable_of_sum_le hn hb,Real.tsum_le_of_sum_le hn hb⟩

lemma Tight.limit (h : Tight F) (hf : ∀ j, Tendsto (fun n => F n j) atTop (𝓝 (f j))) :
    Summable f := by
  obtain ⟨N,hN⟩ := (h.tails 1 zero_lt_one).exists
  have hn (j : ℕ) := ge_of_tendsto (hf j) (Eventually.of_forall (fun n => h.nn n j))
  have ht := tendsto_finsetSum (Finset.range N) (fun j _ => hf j)
  let B := ∑ j ∈ Finset.range N, f j
  refine (sum_closed (C:=B+1+1) hn hf ?_).1
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one B))] with n h'
  refine ⟨h.nn n,h.sum n,?_⟩
  rw [← (h.sum n).sum_add_tsum_nat_add N]
  exact add_le_add (show ∑ j ∈ Finset.range N, F n j < B+1 from h').le (hN n)

lemma Tight.zero (h : Tight F) (hf : ∀ j, Tendsto (fun n => F n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j, F n j) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun c hc => .of_forall fun n =>
    hc.trans_le (tsum_nonneg (h.nn n)),?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := (h.tails _ (half_pos hε)).exists
  have ht := tendsto_finsetSum (Finset.range N) (fun j _ => hf j)
  simp only [Finset.sum_const_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [← (h.sum n).sum_add_tsum_nat_add N]
  exact (add_lt_add_of_lt_of_le hn (hN n)).trans_eq (add_halves _)

lemma Tight.plus_error (h : Tight F) (hg : ∀ n j, 0 ≤ G n j)
    (he : Summable e) (hen : ∀ j, 0 ≤ e j) (hc : 0 ≤ C)
    (hb : ∀ n j, G n j ≤ C * (F n j + e j)) : Tight G :=
  ((h.add (Tight.const hen he)).mul hc).of_le hg hb

end Squares
end FLRW
