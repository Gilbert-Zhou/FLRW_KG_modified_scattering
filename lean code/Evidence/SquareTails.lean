import FLRW.Squares.Equivalent
open Filter Topology Real
#check Summable.sum_add_tsum_nat_add
#check tendsto_sum_nat_add
#check Real.sum_mul_le_sqrt_mul_sqrt
#check summable_nat_add_iff
#check Summable.tsum_eq_zero_add
#print axioms Summable.sum_add_tsum_nat_add
#print axioms tendsto_sum_nat_add
#print axioms Real.sum_mul_le_sqrt_mul_sqrt
#print axioms summable_nat_add_iff
#print axioms Summable.tsum_eq_zero_add
example {f : ℕ → ℝ} (h : Summable f) :
    Tendsto (fun n => (∑' i, f i) - ∑ i ∈ Finset.range n, f i) atTop (𝓝 0) := by
  refine (tendsto_sum_nat_add f).congr (fun n => ?_)
  rw [eq_sub_iff_add_eq,add_comm,h.sum_add_tsum_nat_add]
