import FLRW.Squares.Truncate

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}

namespace Squares
variable {f g e : ℕ → ℝ} {F G : ℕ → ℕ → ℝ} {X : Type*} {l : Filter X}

lemma shifted_tail (f : ℕ → ℝ) (k N : ℕ) :
    tail (fun j => f (j+k)) N = tail f (N+k) := by simp [tail,Nat.add_assoc]

lemma Tight.shift (h : Tight F) (k : ℕ) : Tight (fun n j => F n (j+k)) := by
  refine ⟨fun _ _ => h.nn _ _,fun n => (summable_nat_add_iff k).mpr (h.sum n),?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.tails ε hε)
  filter_upwards [eventually_ge_atTop N] with n hn i
  rw [shifted_tail]
  exact hN _ (by omega) i

lemma Tight.unshift (hn : ∀ n j, 0 ≤ F n j) (k : ℕ)
    (h : Tight (fun n j => F n (j+k))) : Tight F := by
  refine ⟨hn,fun n => (summable_nat_add_iff k).mp (h.sum n),?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.tails ε hε)
  filter_upwards [eventually_ge_atTop (N+k)] with n hh i
  have he := hN (n-k) (by omega) i
  rwa [shifted_tail,Nat.sub_add_cancel (by omega : k ≤ n)] at he

lemma Tight.of_eventually_le (h : Tight G) (hn : ∀ n j, 0 ≤ F n j)
    (hb : ∀ᶠ j in atTop, ∀ n, F n j ≤ G n j) : Tight F := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hb
  exact Tight.unshift hn k ((h.shift k).of_le (fun _ _ => hn _ _)
    (fun n j => hk (j+k) (by omega) n))

lemma Tight.triple (h : Tight G) (hc : 0 ≤ C) (hn : ∀ n j, 0 ≤ F n j)
    (hb : ∀ᶠ j in atTop, ∀ n, F n (j+1) ≤ C * (G n j + G n (j+1) + G n (j+2))) :
    Tight F :=
  Tight.unshift hn 1 ((((h.add (h.shift 1)).add (h.shift 2)).mul hc).of_eventually_le
    (fun _ _ => hn _ _) hb)

end Squares
end FLRW
