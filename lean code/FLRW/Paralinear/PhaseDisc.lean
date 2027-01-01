import FLRW.Paralinear.Increment

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

namespace Model
open Radial
variable (M : Model d)

theorem phaseD_disc :
    ∃ K : ℝ, 0 < K ∧ ∀ t L : ℝ, 0 ≤ L → ∀ z w : ℂ, ‖z‖ ≤ L → ‖w‖ ≤ L →
      ‖M.phaseD t z-M.phaseD t w‖ ≤
      K * |t| * (1+|t| * L^M.k)^3 * L^(M.k-M.θ) * ‖z-w‖^M.θ := by
  obtain ⟨B,hb,hB⟩ := radius_holder M.θ_pos (min_le_right _ _) (min_le_left _ _)
  obtain ⟨C,hc,hC⟩ := shear_holder M M.θ_pos (min_le_right _ _) (min_le_left _ _)
  let B' := B * 2^(M.k-M.θ)
  let C' := C * 2^(M.k-M.θ)
  have hk := M.k_pos
  have hb' := zero_lt_one.trans_le hb
  have hc' := zero_lt_one.trans_le hc
  have hb0 : 0 < B' := by unfold B'; positivity
  have hc0 : 0 < C' := by unfold C'; positivity
  let K := 1 + |M.κ| * B' + |M.κ| * C' + |M.κ|^2 * B' * M.k
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro t L hL z w hz hw
  have h1 := (radius_hom M.k).disc hB M.θ_pos hb'.le hL hz hw
  have h2 := (shear_hom M).disc hC M.θ_pos hc'.le hL hz hw
  let r := fun x : ℂ => ‖x‖^M.k
  let a := -M.κ*t
  have h3 := (wave_diff a r w z).trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg a))
  have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
  have h5 := mul_le_mul h3 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (norm_nonneg _) hw hk.le) hk.le) (abs_nonneg a)) (by positivity) (by positivity)
  refine ((twisted_diff M a w z).trans (add_le_add (add_le_add h3 h4) h5)).trans ?_
  have ha : |a| = |M.κ| * |t| := by unfold a; rw [abs_mul,abs_neg]
  simp only [ha]
  have h6 : 1+|t| * L^M.k ≤ (1+|t| * L^M.k)^3 :=
    le_self_pow₀ (by exact le_add_of_nonneg_right (by positivity)) (by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h6 (by positivity)) (by positivity)) (by positivity))
  unfold K B' C'
  apply sub_nonneg.mp
  ring_nf
  positivity

end Model
end FLRW
