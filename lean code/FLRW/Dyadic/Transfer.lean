import FLRW.Dyadic.Equivalent

noncomputable section
open Real Filter Topology
namespace FLRW.Dyadic
variable {d : ℕ} {s r a C B : ℝ} {u v : CField d}

structure Bounds (d : ℕ) (s r a A B : ℝ) : Prop where
  pos : 0 < A
  pos' : 0 < B
  up : ∀ u : CField d, InH s r u →
    Summable (cost s r a u) ∧ ∑' j, cost s r a u j ≤ A * hNorm s r u^2
  down : ∀ u : CField d, Summable (cost s r a u) →
    InH s r u ∧ hNorm s r u^2 ≤ B * ∑' j, cost s r a u j

lemma bounds (d : ℕ) (hs : 0 < s) (ha : s < a) (r : ℝ) : ∃ A B, Bounds d s r a A B := by
  obtain ⟨A,hA,h₁⟩ := upper_bound d hs ha r
  obtain ⟨B,hB,h₂⟩ := lower_bound d hs ha r
  exact ⟨A,B,hA,hB,h₁,h₂⟩

lemma cost_nn (s r a : ℝ) (u : CField d) (j : ℕ) : 0 ≤ cost s r a u j := sq_nonneg _

lemma cost_sub (s r a : ℝ) (u v : CField d) (j : ℕ) :
    cost s r a (u-v) j ≤ 2*cost s r a u j + 2*cost s r a v j := by
  unfold cost
  exact (pow_le_pow_left₀ (part_nn _ _ _ _ _) (part_sub _ _ _ _ _ _) 2).trans
    (by nlinarith [sq_nonneg (part s r a j u - part s r a j v)])

lemma cost_self (s r a : ℝ) (u v : CField d) (j : ℕ) :
    cost s r a u j ≤ 2*cost s r a (u-v) j + 2*cost s r a v j := by
  unfold cost
  exact (pow_le_pow_left₀ (part_nn _ _ _ _ _) (part_self _ _ _ _ _ _) 2).trans
    (by nlinarith [sq_nonneg (part s r a j (u-v) - part s r a j v)])

variable {A : ℝ}

lemma Bounds.dominate (h : Bounds d s r a A B) {g : ℕ → ℝ} (hg : Summable g)
    (hv : ∀ j, cost s r a v j ≤ g j) :
    InH s r v ∧ hNorm s r v ^ 2 ≤ B * ∑' j, g j := by
  have ht := Summable.of_nonneg_of_le (cost_nn _ _ _ _) hv hg
  obtain ⟨hi,hb⟩ := h.down v ht
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_left (ht.tsum_le_tsum hv hg) h.pos'.le)⟩

lemma Bounds.transfer (h : Bounds d s r a A B) (hu : InH s r u) (hc : 0 ≤ C)
    (hv : ∀ j, ‖damp a j v‖ ≤ C * ‖damp a j u‖) :
    HBound s r v (√(B*A) * C * hNorm s r u) := by
  obtain ⟨hi,ht⟩ := h.up _ hu
  have he (j : ℕ) : cost s r a v j ≤ C^2 * cost s r a u j := by
    rw [cost,cost,← mul_pow]
    refine pow_le_pow_left₀ (part_nn _ _ _ _ _) ?_ _
    rw [part,part,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv j) (bandWeight_pos _ _ _).le
  obtain ⟨h1,h2⟩ := h.dominate (hi.mul_left (C^2)) he
  have hA := h.pos
  have hB := h.pos'
  have hn := hNorm_nonneg s r u
  refine ⟨h1,le_of_sq_le_sq (h2.trans ?_) (by positivity)⟩
  rw [tsum_mul_left,mul_pow,mul_pow,sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    hB.le).trans_eq (by ring)

end FLRW.Dyadic
