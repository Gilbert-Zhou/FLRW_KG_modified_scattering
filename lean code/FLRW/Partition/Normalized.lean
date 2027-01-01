import FLRW.Partition.Project
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff FourierTransform
namespace FLRW.SquarePartition
variable {d : ℕ} (P : SquarePartition d) {s b r C : ℝ} {j : ℕ} {f g : CField d} {ξ : Space d}

def normalized (j : ℕ) (ξ : Space d) := P.symbol j (freq j • ξ)

def complexSymbol (j : ℕ) : Space d → ℂ := Complex.ofRealCLM ∘ P.normalized j

lemma normalized_smooth (j : ℕ) : ContDiff ℝ ∞ (P.normalized j) := by
  have h : ContDiff ℝ ∞ (fun x : Space d => freq j • x) := by fun_prop
  exact (P.smooth j).comp h

lemma complex_smooth (j : ℕ) : ContDiff ℝ ∞ (P.complexSymbol j) :=
  Complex.ofRealCLM.contDiff.comp (P.normalized_smooth j)

lemma complex_eq (j : ℕ) (ξ : Space d) : P.complexSymbol j ξ = ↑(P.normalized j ξ) := rfl

lemma complex_even (j : ℕ) (ξ : Space d) : P.complexSymbol j (-ξ) = P.complexSymbol j ξ := by
  rw [complex_eq,complex_eq,normalized,normalized,smul_neg,P.even]

lemma uniform_support : ∃ R : ℝ, 0 < R ∧ ∀ j,
    tsupport (P.complexSymbol j) ⊆ Metric.closedBall 0 R := by
  obtain ⟨A,hA⟩ := P.low.isCompact.exists_bound_of_continuousOn
    (continuousOn_id : ContinuousOn (fun ξ : Space d => ξ) _)
  refine ⟨max A 2,by positivity,?_⟩
  intro j
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  rw [Metric.mem_closedBall,dist_zero_right]
  have hm : freq j • ξ ∈ tsupport (P.symbol j) := by
    by_contra hh
    apply hξ
    rw [complex_eq,normalized,image_eq_zero_of_notMem_tsupport hh,Complex.ofReal_zero]
  cases j with
  | zero =>
    rw [freq_zero,one_smul] at hm
    exact (hA _ hm).trans (le_max_left _ _)
  | succ j =>
    have hp := freq_pos (j+1)
    have hb := (P.annulus _ (Nat.succ_pos j) hm).2
    rw [norm_smul,Real.norm_of_nonneg hp.le,mul_comm (2:ℝ)] at hb
    exact ((lt_of_mul_lt_mul_left hb hp.le).le).trans (le_max_right _ _)

lemma complex_compact (j : ℕ) : HasCompactSupport (P.complexSymbol j) := by
  obtain ⟨R,_,h⟩ := P.uniform_support
  exact (isCompact_closedBall _ R).of_isClosed_subset (isClosed_tsupport _) (h j)

lemma normalized_uniform (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ j ξ, ‖iteratedFDeriv ℝ k (P.normalized j) ξ‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := P.uniform k
  obtain ⟨B,hB,hb⟩ := P.low.exists_bound_iteratedFDeriv (P.smooth 0) k
  refine ⟨max A B,by positivity,?_⟩
  intro j ξ
  cases j with
  | zero =>
    rw [show P.normalized 0 = P.symbol 0 by funext x; simp [normalized]]
    exact (hb k le_rfl ξ).trans (le_max_right _ _)
  | succ j => exact (ha _ (Nat.succ_pos j) ξ).trans (le_max_left _ _)

lemma complex_uniform (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ j ξ, ‖iteratedFDeriv ℝ k (P.complexSymbol j) ξ‖ ≤ C := by
  obtain ⟨A,ha,hA⟩ := P.normalized_uniform k
  refine ⟨‖Complex.ofRealCLM‖*A,by positivity,fun j ξ => ?_⟩
  have hk : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
    (P.normalized_smooth j).contDiffAt hk).trans (mul_le_mul_of_nonneg_left
      (hA j ξ) (norm_nonneg _))

end FLRW.SquarePartition
