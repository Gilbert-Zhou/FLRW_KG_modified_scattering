import FLRW.Squares.Limits

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}
variable {U V W : ℕ → CField d} {F : ℕ → ℕ → CField d} {X : Type*} {l : Filter X}
variable {η q : ℝ}

def margin (η r : ℝ) (j : ℕ) := logScale j ^ r * freq j^(-η)
def marginSq (η r : ℝ) (n : ℕ) := margin η r (n+1) ^ 2

lemma margin_pos (η r : ℝ) (j : ℕ) : 0 < margin η r j :=
  mul_pos (rpow_pos_of_pos (logScale_pos _) _) (rpow_pos_of_pos (freq_pos _) _)

lemma marginSq_nn (η r : ℝ) (n : ℕ) : 0 ≤ marginSq η r n := sq_nonneg _

lemma weighted_margin (s η r : ℝ) (j : ℕ) :
    bandWeight s r j * freq j^(-(s+η)) = margin η r j := by
  rw [bandWeight,mul_comm (freq j^s),mul_assoc,← rpow_add (freq_pos _),
    show s+ -(s+η) = -η by ring,margin]

lemma bandWeight_shift (s r q : ℝ) (j : ℕ) :
    bandWeight s (r+q) j = bandWeight s r j * logScale j^q := by
  rw [bandWeight,bandWeight,rpow_add (logScale_pos _),mul_assoc]

lemma bandWeight_next (s r : ℝ) (j : ℕ) :
    bandWeight s (r+1) j = bandWeight s r j * logScale j := by
  rw [bandWeight_shift,rpow_one]

lemma bandWeight_prev (s r : ℝ) (j : ℕ) :
    bandWeight s (r-1) j * logScale j = bandWeight s r j := by
  rw [← bandWeight_next,sub_add_cancel]

theorem margin_bound (hη : 0 < η) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, marginSq η r j ≤ C*freq (j+1)^(-η) := by
  obtain ⟨C,hc,h⟩ := logWeight_le_power (half_pos hη) r
  refine ⟨C^2,by positivity,?_⟩
  intro j
  have h0 := freq_pos (j+1)
  have hh : margin η r (j+1) ≤ C*freq (j+1)^(-(η/2)) := by
    rw [margin,show -(η/2) = η/2+ -η by ring,rpow_add h0,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _ (freq_one _)) (by positivity)
  refine (pow_le_pow_left₀ (margin_pos _ _ _).le hh 2).trans_eq ?_
  rw [mul_pow,sq (freq _ ^ _),← rpow_add h0,show -(η/2)+ -(η/2) = -η by ring]

theorem margin_sum (hη : 0 < η) (r : ℝ) : Summable (marginSq η r) := by
  obtain ⟨C,hc,h⟩ := margin_bound hη r
  have hh := summable_geometric_of_lt_one
    (by positivity : (0:ℝ) ≤ (2:ℝ)^(-η))
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hη))
  refine Summable.of_nonneg_of_le (marginSq_nn _ _) h ?_
  simp only [freq_rpow]
  exact ((summable_nat_add_iff 1).mpr hh).mul_left C

def bandValue (s r : ℝ) (U : ℕ → CField d) (j : ℕ) := bandWeight s r j * ‖U j‖

lemma bandValue_nonneg (s r : ℝ) (U : ℕ → CField d) (j : ℕ) : 0 ≤ bandValue s r U j :=
  mul_nonneg (bandWeight_pos _ _ _).le (norm_nonneg _)

lemma bandValue_sq (s r : ℝ) (U : ℕ → CField d) (n : ℕ) :
    bandValue s r U (n+1)^2 = bandTerm s r U n := by rw [bandValue,mul_pow,bandTerm]

end FLRW
