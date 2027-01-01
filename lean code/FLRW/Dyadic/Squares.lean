import FLRW.Dyadic.Cut

noncomputable section
open Real Set Filter Topology
namespace FLRW.Dyadic
variable {s r a q C : ℝ}

lemma geo_squares (hq : 0 < q) (hq1 : q < 1)
    {t : Finset ℕ} (f : ℕ → ℕ) (hf : Set.InjOn f t) (g : ℕ → ℝ)
    (hg : ∀ j ∈ t, 0 ≤ g j) (h : ∀ j ∈ t, g j ≤ C * q^(f j)) :
    ∑ j ∈ t, g j ^ 2 ≤ C^2 * (1-q^2)⁻¹ := by
  have hq2 : q^2 < 1 := by nlinarith
  have ht := summable_geometric_of_lt_one (sq_nonneg q) hq2
  calc
    _ ≤ ∑ j ∈ t, C^2 * (q^2)^(f j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      simpa only [mul_pow,← pow_mul,Nat.mul_comm] using pow_le_pow_left₀ (hg j hj) (h j hj) 2
    _ = C^2 * ∑ j ∈ t.image f, (q^2)^j := by rw [← Finset.mul_sum,Finset.sum_image hf]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((ht.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      (tsum_geometric_of_lt_one (sq_nonneg q) hq2)) (sq_nonneg _)

lemma squares_upper (hs : 0 < s) (ha : s < a) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ t : Finset ℕ,
      ∑ j ∈ t, item s r a j x ^ 2 ≤ C * W s r x ^ 2 := by
  obtain ⟨δ,hδ,h⟩ := exists_between (lt_min hs (sub_pos.mpr ha))
  let q := (2:ℝ)^(-δ)
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq2 : 0 < 1-q^2 := by nlinarith
  obtain ⟨C,hC,h1⟩ := low hδ (lt_min_iff.mp h).1 r a
  obtain ⟨D,hD,h2⟩ := high hδ (show s < a-δ by linarith [(lt_min_iff.mp h).2]) r
  refine ⟨(C^2+D^2) * (1-q^2)⁻¹,by positivity,?_⟩
  intro x hx t
  obtain ⟨n,hn,hn'⟩ := dyadic_index hx
  have hx0 := zero_le_one.trans hx
  let l := t.filter (fun j => j ≤ n)
  let u := t.filter (fun j => ¬ j ≤ n)
  have hl : Set.InjOn (fun j => n-j) l := by
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp at he
    omega
  have hu : Set.InjOn (fun j => j-(n+1)) u := by
    intro i hi j hj he
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp at he
    omega
  have hb := geo_squares hq hq1 _ hl (fun j => item s r a j x)
    (fun _ _ => item_nn hx0 _ _ _ _) (fun j hj => h1 x n j hn (Finset.mem_filter.mp hj).2)
  have hc := geo_squares hq hq1 _ hu (fun j => item s r a j x)
    (fun _ _ => item_nn hx0 _ _ _ _) (fun j hj => h2 x (n+1) j hx hn'.le
      (Nat.succ_le_of_lt (not_le.mp (Finset.mem_filter.mp hj).2)))
  rw [← Finset.sum_filter_add_sum_filter_not t (fun j => j ≤ n)]
  exact (add_le_add hb hc).trans_eq (by ring)

end FLRW.Dyadic
