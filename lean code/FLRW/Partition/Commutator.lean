import FLRW.Partition.Convolution

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff FourierTransform
namespace FLRW.SquarePartition
variable {d : ℕ} (P : SquarePartition d) {s b r C : ℝ} {j : ℕ} {f g : CField d} {ξ : Space d}


lemma commutator_eq (D : CField d →L[ℝ] CField d) (u : CField d) (j : ℕ) :
    P.project j (D u) - D (P.project j u) =
      ∫ x, P.kernel j x • (move x (D u) - D (move x u)) := by
  rw [P.convolution,P.convolution,← D.integral_comp_comm (P.orbit_integrable j u),
    ← integral_sub (P.orbit_integrable j (D u)) (D.integrable_comp (P.orbit_integrable j u))]
  simp only [map_smul,smul_sub]

theorem commutator_le {τ : ℝ} (ht : 0 ≤ τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (D : CField d →L[ℝ] CField d) (u : CField d) (H : ℝ),
      0 ≤ H → (∀ x, ‖move x (D u) - D (move x u)‖ ≤ H * ‖x‖^τ * ‖u‖) →
      ‖P.project j (D u) - D (P.project j u)‖ ≤ C * freq j^(-τ) * H * ‖u‖ := by
  obtain ⟨C,hc,h⟩ := P.kernel_moment ht
  refine ⟨C,hc,?_⟩
  intro j D u H hH hd
  rw [P.commutator_eq]
  refine (norm_integral_le_of_norm_le (((h j).1.mul_const H).mul_const ‖u‖) ?_).trans ?_
  · filter_upwards with x
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hd x) (abs_nonneg _)).trans_eq (by ring)
  rw [integral_mul_const,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h j).2 hH) (norm_nonneg _)

end FLRW.SquarePartition
