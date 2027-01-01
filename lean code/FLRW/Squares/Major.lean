import FLRW.Squares.Margin

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}
variable {U V W : ℕ → CField d} {F : ℕ → ℕ → CField d} {X : Type*} {l : Filter X}
variable {η q p : ℝ} {G : ℕ → ℕ → CField d}

/-- Uniform comparison of weighted band lengths, indexed as in the paper. -/
def BandMajor (s r q η p C D : ℝ) (U V : ℕ → CField d) : Prop :=
  ∀ j, 1 ≤ j → bandValue s r U j ≤ C*bandValue s q V j + D*margin η p j

namespace BandMajor

lemma sq_le (h : BandMajor s r q η p C D U V) (n : ℕ) :
    bandTerm s r U n ≤ (2*C^2)*bandTerm s q V n + (2*D^2)*marginSq η p n := by
  rw [← bandValue_sq,← bandValue_sq,marginSq]
  refine (pow_le_pow_left₀ (bandValue_nonneg _ _ _ _) (h (n+1) (Nat.succ_pos n)) 2).trans ?_
  linarith only [sq_nonneg (C*bandValue s q V (n+1) - D*margin η p (n+1))]

lemma finite (h : BandMajor s r q η p C D U V) (hη : 0 < η) (hv : BandFinite s q V) :
    BandFinite s r U :=
  Summable.of_nonneg_of_le (bandTerm_nonneg _ _ _) h.sq_le
    (((show Summable _ from hv).mul_left _).add ((margin_sum hη p).mul_left _))

lemma tail (h : BandMajor s r q η p C D U V) (hη : 0 < η) (hv : BandFinite s q V)
    (N : ℕ) : Squares.tail (bandTerm s r U) N ≤
    (2*C^2)*Squares.tail (bandTerm s q V) N + (2*D^2)*Squares.tail (marginSq η p) N := by
  have h1 : Summable (fun j => (2*C^2)*bandTerm s q V j) := Summable.mul_left _ hv
  have h2 : Summable (fun j => (2*D^2)*marginSq η p j) := (margin_sum hη p).mul_left _
  refine (Squares.tail_mono (h.finite hη hv) (h1.add h2) h.sq_le N).trans_eq ?_
  refine (Squares.tail_add h1 h2 N).trans ?_
  rw [Squares.tail_smul,Squares.tail_smul]

lemma norm_sq (h : BandMajor s r q η p C D U V) (hη : 0 < η) (hv : BandFinite s q V) :
    bandNorm s r U ^ 2 ≤ (2*C^2)*bandNorm s q V ^ 2 + (2*D^2)*(∑' n, marginSq η p n) := by
  simpa only [Squares.tail,add_zero,bandNorm_sq] using h.tail hη hv 0

lemma tight (h : ∀ n, BandMajor s r q η p C D (F n) (G n)) (hη : 0 < η)
    (hv : BandTight s q G) : BandTight s r F := by
  have hh := (Squares.Tight.const (marginSq_nn η p) (margin_sum hη p)).mul
    (show 0 ≤ 2*D^2 by positivity)
  exact ((Squares.Tight.mul hv (show 0 ≤ 2*C^2 by positivity)).add hh).of_le
    (fun _ _ => bandTerm_nonneg _ _ _ _) (fun n => (h n).sq_le)

end BandMajor
end FLRW
