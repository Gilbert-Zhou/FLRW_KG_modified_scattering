import FLRW.Middle.Work

noncomputable section
open Real Set Filter Topology
namespace FLRW.Middle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u v g : E} {S T F H : E →L[ℝ] E} {t : ℝ}
variable {P Q R : E →L[ℝ] E} {e : E} {p Z X B C K L G : ℝ}

lemma change_bound (hx : ‖u‖ ≤ X) (hp : 0 ≤ p) (hz : 0 ≤ Z) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hk : 0 ≤ K) (hl : 0 ≤ L) (hg : 0 ≤ G)
    (he : ‖e‖ ≤ C*(p*Z*X+B)) (hv : ‖v‖ ≤ L*(X+B))
    (hR : ‖R‖ ≤ K*p*Z) (hT : ‖P+Q‖ ≤ K*p*Z) (hT' : ‖P+Q‖ ≤ K)
    (hG : ‖P‖*‖g‖ ≤ G*(p*Z*X)) :
    |changeRate P Q R u v g e| ≤ 2*(C+K+2*K*L+2*G)*(p*X^2*Z+B*X) := by
  have hx0 := (norm_nonneg _).trans hx
  have h1 := (abs_real_inner_le_norm u e).trans (mul_le_mul hx he (norm_nonneg _) hx0)
  have h2 := (quadratic_bound R u).trans (mul_le_mul hR
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _) (by positivity))
  have h3 := (work_bound P u g).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hG (by norm_num)) hx (norm_nonneg _) (by positivity))
  have ht : ‖P+Q‖*‖v‖ ≤ K*p*Z*(L*X)+K*(L*B) := by
    refine (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans ?_
    rw [mul_add,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hT (by positivity))
      (mul_le_mul_of_nonneg_right hT' (by positivity))
  have h4 := (work_bound (P+Q) u v).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ht (by norm_num)) hx (norm_nonneg _) (by positivity))
  rw [changeRate,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h4)) h3))
      (by norm_num : (0:ℝ)≤2)).trans ?_
  linarith [mul_nonneg hk (mul_nonneg hb hx0),mul_nonneg hg (mul_nonneg hb hx0)]

lemma endpoint (hx : ‖u‖ ≤ X) (hT : ‖P+Q‖ ≤ K*p) :
    |‖u‖^2 - modified P Q u| ≤ 2*K*(p*X^2) := by
  rw [modified,sub_sub_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left ((quadratic_bound (P+Q) u).trans (mul_le_mul hT
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _) ((norm_nonneg _).trans hT)))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end FLRW.Middle
