import FLRW.Wave.Front

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {d : ℕ} {s r p b₁ A C D L δ K η : ℝ}
  {P : SquarePartition d} {W : CField d} {F G : ℕ → CField d}

structure NormData (P : SquarePartition d) (s r b₁ : ℝ) where
  top : ℝ
  down : ℝ
  low : ℝ
  top_bound : P.WeightBound s r top
  down_bound : P.WeightBound s (r-1) down
  low_pos : 0 < low
  order : b₁ < s
  cmp : ∀ ξ : Space d, weight b₁ 0 ξ ≤ low * weight s (r-1) ξ

lemma norm_data (P : SquarePartition d) (r : ℝ) (hb : b₁ < s) :
    Nonempty (NormData P s r b₁) := by
  obtain ⟨B,hb'⟩ := P.weights s r
  obtain ⟨A,ha⟩ := P.weights s (r-1)
  obtain ⟨L,hl,hL⟩ := weight_dominated (d:=d) hb 0 (r-1)
  exact ⟨⟨B,A,L,hb',ha,hl,hb,hL⟩⟩

namespace NormData
variable (N : NormData P s r b₁)
lemma low_bound (h : InH s (r-1) W) : HBound b₁ 0 W (N.low*hNorm s (r-1) W) :=
  h.compare N.low_pos.le N.cmp

lemma from_top (h : InH s r W) : HBound b₁ 0 W (N.low*hNorm s r W) := by
  have hh := h.weaken le_rfl (show r-1 ≤ r by linarith)
  exact (N.low_bound hh.1).mono (mul_le_mul_of_nonneg_left hh.2 N.low_pos.le)

lemma down_to_low (h : BandFinite s (r-1) (bands P W)) :
    HBound b₁ 0 W (N.low*(2*N.down*(‖W‖+bandNorm s (r-1) (bands P W)))) :=
  (N.low_bound (P.plancherel.mpr h)).mono
    (mul_le_mul_of_nonneg_left (N.down_bound.h_bound h) N.low_pos.le)

end NormData

lemma BandMajor.scaled {D' : ℝ}
    (h : BandMajor s r p η p C D F G) (he : 0 < η) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hv : BandFinite s p G) (ht : bandNorm s p G ≤ K*A) (hl : D ≤ D'*A) :
    bandNorm s r F ≤ (2*C*K+2*D'*marginNorm η p)*A := by
  have hh := h.norm he hc hd hv
  have hm : 0 ≤ marginNorm η p := Real.sqrt_nonneg _
  linarith only [hh,mul_le_mul_of_nonneg_left ht hc,mul_le_mul_of_nonneg_right hl hm]

end FLRW
