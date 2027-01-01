import FLRW.Squares.Major

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}
variable {U V W : ℕ → CField d} {F : ℕ → ℕ → CField d} {X : Type*} {l : Filter X}
variable {η q p : ℝ}

lemma BandFinite.mix (h : BandFinite s q V) (k : BandFinite s p W)
    (hb : ∀ j, 1 ≤ j → bandValue s r U j ≤ C*bandValue s q V j+D*bandValue s p W j) :
    BandFinite s r U := by
  refine Summable.of_nonneg_of_le (bandTerm_nonneg _ _ _) ?_
    ((Summable.mul_left (2*C^2) h).add (Summable.mul_left (2*D^2) k))
  intro n
  change bandTerm s r U n ≤ 2*C^2*bandTerm s q V n+2*D^2*bandTerm s p W n
  rw [← bandValue_sq,← bandValue_sq,← bandValue_sq]
  refine (pow_le_pow_left₀ (bandValue_nonneg _ _ _ _) (hb (n+1) (Nat.succ_pos n)) 2).trans ?_
  linarith only [sq_nonneg (C*bandValue s q V (n+1)-D*bandValue s p W (n+1))]

lemma BandFinite.dominated (h : BandFinite s r V)
    (hb : ∀ j, 1 ≤ j → ‖U j‖ ≤ C*‖V j‖) : BandFinite s r U := by
  refine h.mix (D:=0) (C:=C) h ?_
  intro j hj
  rw [zero_mul,add_zero,bandValue,bandValue,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb _ hj) (bandWeight_pos _ _ _).le

lemma major_of_error (r : ℝ) (h : ∀ j, 1 ≤ j → ‖U j-V j‖ ≤ D*freq j^(-(s+η))) :
    BandMajor s r r η r 1 D U V := by
  intro j hj
  rw [bandValue,bandValue,one_mul,← weighted_margin s η r j,mul_left_comm D,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (bandWeight_pos _ _ _).le
  linarith [norm_le_norm_sub_add (U j) (V j),h j hj]

theorem bandFinite_iff_error (r : ℝ) (hη : 0 < η)
    (h : ∀ j, 1 ≤ j → ‖U j-V j‖ ≤ D*freq j^(-(s+η))) :
    BandFinite s r U ↔ BandFinite s r V :=
  ⟨fun hu => (major_of_error (U:=V) (V:=U) (D:=D) r
    (fun j hj => by rw [norm_sub_rev];exact h j hj)).finite hη hu,
    (major_of_error r h).finite hη⟩

end FLRW
