import FLRW.Dyadic.Equivalent
import Mathlib.Analysis.Normed.Group.Tannery
open Filter Topology
#check tendsto_tsum_of_dominated_convergence
#check summable_of_sum_le
#check ENNReal.ofReal_tsum_of_nonneg
#print axioms tendsto_tsum_of_dominated_convergence
#print axioms summable_of_sum_le
#print axioms ENNReal.ofReal_tsum_of_nonneg
example {X : Type*} {l : Filter X} {f : X → ℕ → ℝ} {g : ℕ → ℝ}
    (hg : Summable g) (ht : ∀ n, Tendsto (fun x => f x n) l (𝓝 0))
    (hb : ∀ x n, ‖f x n‖ ≤ g n) :
    Tendsto (fun x => ∑' n, f x n) l (𝓝 0) := by
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := f) (g := fun _ => (0 : ℝ)) hg ht (.of_forall hb)
