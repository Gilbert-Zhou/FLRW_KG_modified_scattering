import FLRW.Squares.Sum

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}

def bands (P : SquarePartition d) (u : CField d) (j : ℕ) := P.project j u

lemma bands_sub (P : SquarePartition d) (u v : CField d) :
    bands P (u-v) = bands P u-bands P v := funext fun j => P.project_sub j u v

theorem bandNorm_sq (s r : ℝ) (F : ℕ → CField d) :
    bandNorm s r F ^ 2 = ∑' n, bandTerm s r F n :=
  Real.sq_sqrt (tsum_nonneg (fun n => by unfold bandTerm; positivity))

lemma bandNorm_nonneg (s r : ℝ) (F : ℕ → CField d) : 0 ≤ bandNorm s r F := Real.sqrt_nonneg _

lemma bandTerm_nonneg (s r : ℝ) (F : ℕ → CField d) (n : ℕ) : 0 ≤ bandTerm s r F n :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

namespace SquarePartition

lemma full_iff (P : SquarePartition d) : Summable (P.full s r u) ↔ BandFinite s r (bands P u) :=
  (summable_nat_add_iff 1).symm

lemma full_sum (P : SquarePartition d) (h : BandFinite s r (bands P u)) :
    ∑' j, P.full s r u j = ‖P.project 0 u‖^2 + bandNorm s r (bands P u)^2 := by
  rw [(P.full_iff.mpr h).tsum_eq_zero_add,full_zero,bandNorm_sq]
  rfl

lemma WeightBound.decompose (h : P.WeightBound s r C) (hu : InH s r u) :
    BandFinite s r (bands P u) ∧
      ‖P.project 0 u‖^2 + bandNorm s r (bands P u)^2 ≤ C^2*hNorm s r u^2 := by
  obtain ⟨hs,hle⟩ := h.upper hu
  have ht := P.full_iff.mp hs
  rw [P.full_sum ht] at hle
  exact ⟨ht,hle⟩

lemma WeightBound.compose (h : P.WeightBound s r C) (hu : BandFinite s r (bands P u)) :
    InH s r u ∧ hNorm s r u^2 ≤
      (2*C^2) * (‖P.project 0 u‖^2 + bandNorm s r (bands P u)^2) := by
  have hh := h.lower (P.full_iff.mpr hu)
  rw [P.full_sum hu] at hh
  exact hh

theorem plancherel (P : SquarePartition d) : InH s r u ↔ BandFinite s r (bands P u) := by
  obtain ⟨C,h⟩ := P.weights s r
  exact ⟨fun hu => (h.decompose hu).1,fun hu => (h.compose hu).1⟩

end SquarePartition
end FLRW
