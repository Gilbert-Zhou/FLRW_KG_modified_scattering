import FLRW.Squares.Weighted

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}
variable {U V W : ℕ → CField d} {F : ℕ → ℕ → CField d} {X : Type*} {l : Filter X}

lemma finite_minkowski (t : Finset ℕ) (f g : ℕ → ℝ) :
    ∑ j ∈ t, (f j+g j)^2 ≤
      (√(∑ j ∈ t, f j^2) + √(∑ j ∈ t, g j^2))^2 := by
  have hh := Real.sum_mul_le_sqrt_mul_sqrt t f g
  simp only [show ∀ x y : ℝ, (x+y)^2 = x^2+2*(x*y)+y^2 by intros; ring,
    Finset.sum_add_distrib,← Finset.mul_sum,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  linarith

lemma BandFinite.partial (h : BandFinite s r U) (t : Finset ℕ) :
    √(∑ j ∈ t, ‖scaledBands s r U j‖^2) ≤ bandNorm s r U := by
  have hh := h.scaled.sum_le_tsum t (fun _ _ => sq_nonneg _)
  refine Real.sqrt_le_sqrt (hh.trans_eq ?_)
  rw [← scaledBands_energy]; rfl

lemma bandNorm_triangle (h : BandFinite s r U) (k : BandFinite s r V) (m : BandFinite s r W) :
    bandNorm s r (U-W) ≤ bandNorm s r (U-V) + bandNorm s r (V-W) := by
  have hn := add_nonneg (bandNorm_nonneg s r (U-V)) (bandNorm_nonneg s r (V-W))
  refine (Real.sqrt_le_iff).mpr ⟨hn,Real.tsum_le_of_sum_le (bandTerm_nonneg _ _ _) ?_⟩
  intro t
  rw [← scaledBands_energy]
  refine (Finset.sum_le_sum (fun j (_ : j ∈ t) =>
    pow_le_pow_left₀ (norm_nonneg _) (show ‖scaledBands s r (U-W) j‖ ≤
      ‖scaledBands s r (U-V) j‖ + ‖scaledBands s r (V-W) j‖ by
      rw [scaledBands_sub,scaledBands_sub,scaledBands_sub,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _) 2)).trans ?_
  exact (finite_minkowski _ _ _).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add ((h.sub k).partial _) ((k.sub m).partial _)) 2)

lemma bandNorm_symm (s r : ℝ) (U V : ℕ → CField d) :
    bandNorm s r (U-V) = bandNorm s r (V-U) := by
  unfold bandNorm
  congr 1
  exact tsum_congr fun n => by rw [bandTerm,bandTerm,Pi.sub_apply,Pi.sub_apply,norm_sub_rev]

@[simp] lemma bandTerm_zero (s r : ℝ) (n : ℕ) :
    bandTerm s r (0 : ℕ → CField d) n = 0 := by simp [bandTerm]

@[simp] lemma bandNorm_zero (s r : ℝ) : bandNorm s r (0 : ℕ → CField d) = 0 := by
  simp [bandNorm]

lemma bandFinite_zero (s r : ℝ) : BandFinite s r (0 : ℕ → CField d) := by
  rw [BandFinite,show bandTerm s r (0 : ℕ → CField d) = 0 from funext (bandTerm_zero s r)]
  exact summable_zero

end FLRW
