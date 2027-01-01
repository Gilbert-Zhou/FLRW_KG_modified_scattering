import FLRW.Late.Calculation

noncomputable section
open Real Set Filter Topology
namespace FLRW.Late
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q R A B : E →L[ℝ] E} {u v e : E} {t : ℝ}
variable {b c k l L K X D N : ℝ}

lemma estimate (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (h1 : b ≤ 1) (hN : 0 ≤ N) (hX : 0 ≤ X)
    (hD : 0 ≤ D) (hQ : ‖Q‖ ≤ N) (hA : ‖A‖ ≤ c)
    (hP : ‖P‖ ≤ k*b) (hR : ‖R‖ ≤ l*b) (hu : ‖u‖ ≤ N*X)
    (hv : ‖v‖ ≤ L*(N*X+D)) (he : ‖e‖ ≤ K*(2*b*(N*X)+D)) :
    ‖residual Q A P R u v e‖ ≤ (2*K + l + k*L + c*k) * (N^2*b*X + N*D) := by
  have h2 := mul_le_mul hP hv (norm_nonneg _) (by positivity)
  have h3 : ‖P‖*‖v‖ ≤ k*L*(b*(N*X)+D) := by
    refine h2.trans ?_
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ k*L*D by positivity)]
  have h4 := mul_le_mul hR hu (norm_nonneg _) (by positivity)
  have h5 := mul_le_mul hA (mul_le_mul hP hu (norm_nonneg _) (by positivity))
    (by positivity) hc
  refine ((residual_bound _ _ _ _ _ _ _).trans (mul_le_mul hQ
    (add_le_add (add_le_add (add_le_add he h4) h3) h5) (by positivity) hN)).trans ?_
  linarith [show 0 ≤ N*D*(K+l+c*k) by positivity]

lemma boundary (hb : 0 ≤ b) (hk : 0 ≤ k) (hN : 0 ≤ N)
    (hQ : ‖Q‖ ≤ N) (hP : ‖P‖ ≤ k*b) (hu : ‖u‖ ≤ N*X) :
    ‖Q u - modified Q P u‖ ≤ k*(N^2*b*X) :=
  ((modified_bound Q P u).trans (mul_le_mul hQ (mul_le_mul hP hu
    (norm_nonneg _) (by positivity)) (by positivity) hN)).trans_eq (by ring)

end FLRW.Late
