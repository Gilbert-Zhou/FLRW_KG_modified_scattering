import FLRW.Compare.Twist

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}
variable {b₁ S γ ζ X : ℝ} {P : SquarePartition d} {U : LowConstants} {j : ℕ}

variable {x t D : ℝ} {ξ : Space d}
open Plane
variable {O : ROp d} {θ : Space d → ℝ} {F : RField d} {X₀ : Data d}

theorem Spectral.twist_position_l2 (h : M.Spectral t u X₀) (ht : 0 ≤ t)
    (hO : PairRot O θ) (hu : PairBand j u) (hC : 0 ≤ C)
    (hb : ∀ ξ ∈ bandSet d j, ‖M.twistPos t (θ ξ) ξ‖ ≤ C) :
    ‖X₀.1-M.C₀ t (O u)‖ ≤ √2*C*‖u‖ := by
  rw [← norm_complexify,← sqrt_sq hC,← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply l2_of_quad (by positivity)
  filter_upwards [h.twist_pos ht hO,hu,quad_amp_complexify (X₀.1-M.C₀ t (O u))]
    with ξ he hx h1
  rw [h1,he]
  by_cases hξ : ξ ∈ bandSet d j
  · exact (sq_fst_le_quad _).trans (quad_op (hb ξ hξ) _)
  simp [hx hξ,quad]

theorem Spectral.twist_force_l2 (h : M.Spectral t u (0,F)) (ht : 0 ≤ t)
    (hO : PairRot O θ) (hf : OnBand j (complexify F)) (hC : 0 ≤ C)
    (hb : ∀ ξ ∈ bandSet d j, ‖M.twistForce t (θ ξ) ξ‖ ≤ C) :
    ‖O u-M.G₀ t F‖ ≤ √2*(2*C)*‖F‖ := by
  rw [← norm_complexify F,← sqrt_sq (by positivity : 0 ≤ 2*C),← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply l2_of_quad (by positivity)
  filter_upwards [h.twist_force ht hO,hf,quad_force F,Lp.coeFn_zero ℂ 2 (volume : Measure (Space d))]
    with ξ he hx h1 h0
  rw [he,← h1]
  by_cases hξ : ξ ∈ bandSet d j
  · exact quad_op (((rot (θ ξ)).opNorm_comp_le _).trans
      (mul_le_mul (norm_rot _) (hb ξ hξ) (norm_nonneg _) (by norm_num))) _
  have hz : freqPair (0,F) ξ = 0 := by simp [freqPair,h0,hx hξ]
  simp [hz,quad]

end FLRW.Model
