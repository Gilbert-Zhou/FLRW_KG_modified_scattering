import FLRW.Partition.Symbol

noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace FLRW.Cutoff
variable {d : ℕ} {x : Space d}

lemma symbol_step (n : ℕ) (x : Space d) :
    symbol (n+1) x ^ 2 = low ((freq (n+1))⁻¹ • x)^2-low ((freq n)⁻¹ • x)^2 := by
  have he : 2 * (freq (n+1))⁻¹ = (freq n)⁻¹ := by
    rw [freq_succ,mul_inv_rev,← mul_assoc]
    norm_num
  rw [symbol,ite_eq_right (Nat.succ_ne_zero _),ring_sq,smul_smul,he]

lemma symbol_partial (n : ℕ) (x : Space d) :
    ∑ j ∈ Finset.range (n+1), symbol j x ^ 2 = low ((freq n)⁻¹ • x)^2 := by
  induction n with
  | zero => simp [symbol_low]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,symbol_step]
    ring

lemma symbol_squares (x : Space d) : HasSum (fun j => symbol j x ^ 2) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) _).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hf : Tendsto freq atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  apply tendsto_const_nhds.congr'
  filter_upwards [hf.eventually (eventually_ge_atTop ‖x‖)] with n hn
  have hx : ‖(freq n)⁻¹ • x‖ ≤ 5/4 := by
    rw [scaled_norm,div_le_iff₀ (freq_pos _)]
    change ‖x‖ ≤ freq n at hn
    linarith [freq_pos n]
  rw [symbol_partial,low_one hx,one_pow]

def partition (d : ℕ) : SquarePartition d where
  symbol := symbol
  smooth := symbol_smooth
  even := symbol_even
  low := by rw [symbol_low]; exact low_compact
  annulus := symbol_annulus
  uniform := by
    intro k
    obtain ⟨C,hc,hC⟩ := (ring_compact (d := d)).exists_bound_iteratedFDeriv ring_smooth k
    refine ⟨C+1,by linarith,?_⟩
    intro j hj ξ
    rw [symbol_rescale hj]
    exact (hC k le_rfl ξ).trans (le_add_of_nonneg_right zero_le_one)
  squares := symbol_squares

end FLRW.Cutoff

theorem FLRW.squarePartition_exists (d : ℕ) : Nonempty (FLRW.SquarePartition d) :=
  ⟨FLRW.Cutoff.partition d⟩
