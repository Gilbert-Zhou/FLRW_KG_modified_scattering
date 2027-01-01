import FLRW.Partition.Window

noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace FLRW.Cutoff
variable {d : ℕ} {x : Space d}

def symbol (j : ℕ) (ξ : Space d) :=
  if j = 0 then low ξ else ringSymbol ((freq j)⁻¹ • ξ)

lemma symbol_smooth (j : ℕ) : ContDiff ℝ ∞ (symbol (d := d) j) := by
  by_cases hj : j = 0
  · rw [show symbol (d := d) j = low from funext fun _ => if_pos hj]
    exact low_smooth
  · simp only [show symbol (d := d) j = fun ξ => ringSymbol ((freq j)⁻¹ • ξ) from
      funext (fun ξ => if_neg hj)]
    have hD : ContDiff ℝ ∞ (fun x : Space d => (freq j)⁻¹ • x) := by fun_prop
    exact ring_smooth.comp hD

lemma symbol_even (j : ℕ) (x : Space d) : symbol j (-x) = symbol j x := by
  simp only [symbol,smul_neg,ring_even,low_even]

lemma symbol_low : symbol (d := d) 0 = low := funext fun _ => if_pos rfl

lemma symbol_rescale {j : ℕ} (hj : 1 ≤ j) :
    (fun ξ : Space d => symbol j (freq j • ξ)) = ringSymbol := by
  funext ξ
  rw [symbol,if_neg (Nat.ne_of_gt hj),inv_smul_smul₀ (freq_pos _).ne']

lemma scaled_norm (j : ℕ) (x : Space d) : ‖(freq j)⁻¹ • x‖ = ‖x‖/freq j := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (freq_pos j)).le,div_eq_inv_mul]

lemma symbol_annulus (j : ℕ) (hj : 1 ≤ j) : tsupport (symbol (d := d) j) ⊆
    {ξ | freq j / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 * freq j} := by
  let S := {ξ : Space d | 5/8 * freq j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 7/4 * freq j}
  have hc : IsClosed S :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hp := freq_pos j
  have h : Function.support (symbol j) ⊆ S := by
    intro ξ hξ
    change symbol j ξ ≠ 0 at hξ
    rw [symbol,if_neg (Nat.ne_of_gt hj)] at hξ
    refine ⟨le_of_not_gt fun h => hξ (ring_inner ?_),le_of_not_gt fun h => hξ (ring_outer ?_)⟩
    · rw [scaled_norm,div_le_iff₀ hp]; exact h.le
    · rw [scaled_norm,le_div_iff₀ hp]; exact h.le
  intro ξ hξ
  have hh := closure_minimal h hc hξ
  constructor <;> linarith [hh.1,hh.2]

end FLRW.Cutoff
