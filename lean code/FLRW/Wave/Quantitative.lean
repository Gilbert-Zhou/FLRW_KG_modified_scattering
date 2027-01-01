import FLRW.Wave.Weighted
import FLRW.Squares.Remainder

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {d : ℕ} {s r η p t D C K : ℝ} {F G : ℕ → CField d}

lemma BandMajor.root_tail (h : BandMajor s r t η p C D F G) (hη : 0 < η)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hg : BandFinite s t G) (N : ℕ)
    (hK : Squares.tail (marginSq η p) N ≤ K*freq N^(-η)) :
    √(Squares.tail (bandTerm s r F) N) ≤
      2*C*√(Squares.tail (bandTerm s t G) N)+2*D*√K*freq N^(-(η/2)) := by
  have h1 := h.tail hη hg N
  have ht : 0 ≤ Squares.tail (bandTerm s t G) N := tsum_nonneg fun _ => bandTerm_nonneg _ _ _ _
  have hh : 0 ≤ K := nonneg_of_mul_nonneg_left
    (le_trans (show 0 ≤ Squares.tail (marginSq η p) N from
      tsum_nonneg fun _ => marginSq_nn _ _ _) hK) (rpow_pos_of_pos (freq_pos _) _)
  have hp : (freq N^(-(η/2)))^2 = freq N^(-η) := by
    rw [sq,← rpow_add (freq_pos _),show -(η/2)+ -(η/2) = -η by ring]
  have h0 := freq_pos N
  have he := root_pair (mul_nonneg hc (sqrt_nonneg (Squares.tail (bandTerm s t G) N)))
    (show 0 ≤ D*√K*freq N^(-(η/2)) by positivity)
    (z:=Squares.tail (bandTerm s r F) N) (by
      simp only [mul_pow,hp,Real.sq_sqrt ht,Real.sq_sqrt hh]
      linarith only [h1,mul_le_mul_of_nonneg_left hK (show 0 ≤ 2*D^2 by positivity)])
  exact he.trans_eq (by ring)

end FLRW
