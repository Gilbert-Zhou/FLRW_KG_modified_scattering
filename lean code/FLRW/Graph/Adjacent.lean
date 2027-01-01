import FLRW.Graph.Comparison
import FLRW.Squares.Overlap

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {i j : ℕ}

lemma bandWeight_adjacent (s r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {i j : ℕ}, i ≤ j+1 → j ≤ i+1 →
      bandWeight s r j ≤ C*bandWeight s r i := by
  obtain ⟨C,hc,h⟩ := Dyadic.W_local s r (by norm_num : (0:ℝ) < 2)
  refine ⟨C,hc,?_⟩
  intro i j h1 h2
  exact h _ _ (freq_one i) (freq_one j) ((freq_mono h2).trans_eq
    ((freq_succ _).trans (mul_comm _ _))) ((freq_mono h1).trans_eq
    ((freq_succ _).trans (mul_comm _ _)))

namespace Model
variable {d : ℕ} (M : Model d)

lemma transition_mul (i : ℕ) : M.transition i = (i:ℝ)*M.transition 1 := by
  simp only [transition_eq,freq,pow_one,Real.log_pow]
  ring

lemma transition_adjacent (h1 : i ≤ j+1) (h2 : j ≤ i+1) :
    |M.transition j-M.transition i| ≤ M.transition 1 := by
  have hi : (i:ℝ) ≤ j+1 := by exact_mod_cast h1
  have hj : (j:ℝ) ≤ i+1 := by exact_mod_cast h2
  rw [M.transition_mul j,M.transition_mul i,← sub_mul,abs_mul,
    abs_of_nonneg (M.transition_nn 1)]
  exact mul_le_of_le_one_left (M.transition_nn _) (abs_le.mpr ⟨by linarith,by linarith⟩)

lemma transition_adjacent_end (hi : 1 ≤ i) (h : j ≤ i+1) :
    |M.transition j| ≤ bandEnd (4/M.σ) i := by
  have hj : (j:ℝ) ≤ 2*i := by exact_mod_cast (show j ≤ 2*i by omega)
  have he : bandEnd (4/M.σ) i = 2*M.transition i := by
    rw [bandEnd,transition_eq];ring
  rw [abs_of_nonneg (M.transition_nn j),he,M.transition_mul j,M.transition_mul i,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hj (M.transition_nn _)

end Model
end FLRW


open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}

namespace GraphData
variable (g : M.GraphData P s b η A)
variable {i : ℕ}

def stepCost (M : Model d) (b A : ℝ) := opCost M b A * logScale 1
lemma stepCost_pos (M : Model d) (b : ℝ) (ha : 0 < A) :
    0 < stepCost M b A := mul_pos (opCost_pos M b ha) (logScale_pos _)

include g in
lemma transfer_adjacent (h : HBound b 0 W A) (h1 : i ≤ j+1) (h2 : j ≤ i+1) :
    ‖M.phaseOp (M.transition j) W (P.project i W)‖ ≤ stepCost M b A*‖M.Y P W i‖ := by
  obtain ⟨hw,hW⟩ := peak_bound h g.lower
  have hq : ‖M.transferOp (M.transition j) W (M.transition i)‖ ≤ stepCost M b A :=
    phase_norm M ((M.R_bounded _ _).mpr hw) (by rw [M.R_supNorm];exact hW)
      (M.transition_adjacent h1 h2)
  have hh := (M.transferOp (M.transition j) W (M.transition i)).le_of_opNorm_le hq
    (M.Y P W i)
  rw [Y,← mul_apply_eq_comp,M.transfer_phase hw] at hh
  exact hh

lemma adjacent (h : HBound b 0 W A) (hi : 1 ≤ i) (h1 : i ≤ j+1) (h2 : j ≤ i+1) :
    ‖P.project i (M.R (M.transition j) W)‖ ≤ stepCost M b A*‖M.B P W i‖ +
      (1+stepCost M b A)*g.D*freq i^(-(s+3*η)) := by
  have he := g.error h hi (M.transition_adjacent_end hi h2)
  have ht := g.transfer_adjacent h h1 h2
  have hm := abs_le.mp ((abs_norm_sub_norm_le _ _).trans (g.BY h hi))
  have hk := (stepCost_pos M b g.size).le
  linarith only [(abs_le.mp ((abs_norm_sub_norm_le _ _).trans he)).2,ht,
    mul_le_mul_of_nonneg_left hm.1 hk]

end GraphData
end FLRW.Model
