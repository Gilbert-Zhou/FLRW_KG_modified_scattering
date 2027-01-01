import FLRW.Squares.Equivalent

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}

namespace Squares
variable {f g e : ℕ → ℝ} {F G : ℕ → ℕ → ℝ} {X : Type*} {l : Filter X}

def tail (f : ℕ → ℝ) (N : ℕ) := ∑' j, f (j+N)

lemma tail_le (hf : Summable f) (hf' : ∀ j, 0 ≤ f j) (N : ℕ) :
    tail f N ≤ ∑' j, f j := by
  have hh := hf.sum_add_tsum_nat_add N
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) =>
    hf' j)).trans_eq hh

lemma tail_mono (hf : Summable f) (hg : Summable g) (h : ∀ j, f j ≤ g j) (N : ℕ) :
    tail f N ≤ tail g N :=
  ((summable_nat_add_iff N).mpr hf).tsum_le_tsum (fun _ => h _) ((summable_nat_add_iff N).mpr hg)

lemma tail_add (hf : Summable f) (hg : Summable g) (N : ℕ) :
    tail (f+g) N = tail f N + tail g N :=
  ((summable_nat_add_iff N).mpr hf).tsum_add ((summable_nat_add_iff N).mpr hg)

lemma tail_smul (c : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    tail (fun i => c*f i) N = c*tail f N := tsum_mul_left

structure Tight (F : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ n j, 0 ≤ F n j
  sum : ∀ n, Summable (F n)
  tails : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ n, tail (F n) N ≤ ε

namespace Tight

lemma const (hn : ∀ j, 0 ≤ f j) (hf : Summable f) : Tight (fun _ => f) := by
  refine ⟨fun _ => hn,fun _ => hf,?_⟩
  intro ε hε
  filter_upwards [(tendsto_sum_nat_add f).eventually (gt_mem_nhds hε)] with N hN n
  exact (show tail f N < ε from hN).le

lemma of_le (h : Tight G) (hn : ∀ n j, 0 ≤ F n j) (hb : ∀ n j, F n j ≤ G n j) : Tight F := by
  have hf := fun n => Summable.of_nonneg_of_le (hn n) (hb n) (h.sum n)
  refine ⟨hn,hf,?_⟩
  intro ε hε
  filter_upwards [h.tails _ hε] with N hN n
  exact (tail_mono (hf _) (h.sum n) (hb n) N).trans (hN n)

lemma add (h : Tight F) (k : Tight G) : Tight (fun n j => F n j + G n j) := by
  refine ⟨fun n j => add_nonneg (h.nn n j) (k.nn n j),fun n => (h.sum n).add (k.sum n),?_⟩
  intro ε hε
  filter_upwards [h.tails _ (half_pos hε),k.tails _ (half_pos hε)] with N hN hN' n
  change tail (F n+G n) N ≤ _
  rw [tail_add (h.sum n) (k.sum n)]
  exact (add_le_add (hN n) (hN' n)).trans_eq (add_halves _)

lemma mul (h : Tight F) (hc : 0 ≤ C) : Tight (fun n j => C*F n j) := by
  refine ⟨fun n j => mul_nonneg hc (h.nn n j),fun n => (h.sum n).mul_left _,?_⟩
  intro ε hε
  filter_upwards [h.tails _ (div_pos hε (show 0 < C+1 by positivity))] with N hN n
  rw [tail_smul]
  exact (mul_le_mul_of_nonneg_left (hN n) hc).trans (by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)];linarith)

lemma small (hn : ∀ n j, 0 ≤ F n j) (hf : ∀ n, Summable (F n))
    (ht : Tendsto (fun n => ∑' j, F n j) atTop (𝓝 0)) : Tight F := by
  refine ⟨hn,hf,?_⟩
  intro ε hε
  obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  have hh : ∀ᶠ N in atTop, ∀ n ∈ Finset.range m, tail (F n) N ≤ ε :=
    (Filter.eventually_all_finset _).mpr fun n _ =>
      ((Tight.const (hn n) (hf n)).tails ε hε).mono fun _ h => h 0
  filter_upwards [hh] with N hN n
  rcases lt_or_ge n m with h|h
  · exact hN n (Finset.mem_range.mpr h)
  exact (tail_le (hf n) (hn n) N).trans (show (∑' j, F n j) < ε from hm n h).le

end Tight
end Squares
end FLRW
