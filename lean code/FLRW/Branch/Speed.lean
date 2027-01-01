import FLRW.Branch.Transfer

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}
open scoped FourierTransform ContDiff
variable {φ : Space d → ℂ} {A B : Amplitude d}
variable {R ε : ℝ} {ξ : Space d}
variable {p : Path d} {c : ℝ → ℂ}

lemma Orders.raise_half (ho : Orders (s-1/2) r μ r') :
    Orders s r (μ+1/2) r' := by
  have hp := ho.positive
  rcases ho with ⟨_,h⟩|⟨_,h,h'⟩
  · exact Or.inl ⟨by linarith,by linarith⟩
  exact Or.inr ⟨by linarith,by linarith,h'⟩

lemma Orders.below_half (ho : Orders (s-1/2) r μ r') : Orders s r μ r' :=
  Or.inl ⟨ho.positive,by linarith [ho.le]⟩

lemma split_growth (hy : 0 < y) (μ r a : ℝ) :
    growthFactor (μ+a) r y = y^a*growthFactor μ r y := by
  rw [growthFactor,growthFactor,rpow_add hy];ring

lemma speed_factor (M : Model d) :
    Tendsto (fun y : ℝ => √2*M.velConstant*(y^(1/2:ℝ)*exp (-(M.ν/2)*y))) atTop (𝓝 0) := by
  simpa only [mul_zero] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (1/2:ℝ) _ (half_pos M.ν_pos)).const_mul (√2*M.velConstant)

lemma speed_estimate (he : M.AmplitudeOf p g) (hy : 1 ≤ y) (hu : InH (μ+1/2) r (g y)) :
    HBound μ r (complexify (M.v p (time y)).2-complexify (M.D₀ (time y) (g y)))
      (√2*M.velConstant*exp (-(M.ν/2)*y)*hNorm (μ+1/2) r (g y)) := by
  have h₀ := zero_le_one.trans hy
  have hp := time_nonneg h₀
  have h := (he.at_time h₀).velocity_estimate hp le_rfl (by norm_num) hu
  rw [T_rpow_eq hp,ell_time,map_sub,show -M.ν*(1/2) = -(M.ν/2) by ring] at h
  exact h

lemma speed_bound (he : M.AmplitudeOf p g) (hy : 1 ≤ y) (hu : InH (μ+1/2) r (g y)) :
    hNorm μ r (complexify (M.v p (time y)).2-complexify (M.D₀ (time y) (g y))) /
      growthFactor μ r y ≤ √2*M.velConstant*(y^(1/2:ℝ)*exp (-(M.ν/2)*y))*
        (hNorm (μ+1/2) r (g y)/growthFactor (μ+1/2) r y) := by
  have h₁ := zero_lt_one.trans_le hy
  refine (div_le_div_of_nonneg_right (speed_estimate he hy hu).2 (growth_pos hy μ r).le).trans_eq ?_
  rw [split_growth h₁]
  have h₂ := rpow_pos_of_pos h₁ (1/2:ℝ)
  field_simp

end Model
end FLRW
