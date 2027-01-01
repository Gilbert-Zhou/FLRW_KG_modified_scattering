import FLRW.Fractional.Sections

/-! Both finiteness and the identity are needed, since a Bochner integral
of a nonintegrable function is defined to be zero. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {ρ : ℝ}

theorem diffJoint_iff (ρ : ℝ) (i : Fin d) (u : CField d) :
    Integrable (Function.uncurry (diffJoint ρ i u)) (volume.prod volume) ↔
    Integrable (diffForm ρ i u) := by
  rw [integrable_prod_iff (diffJoint_meas _ _ _)]
  have hi : ∀ᵐ z ∂volume, Integrable (fun ξ => Function.uncurry (diffJoint ρ i u) (z,ξ)) :=
    .of_forall fun z => (diffJoint_spatial ρ i u z).1
  rw [and_iff_right hi]
  have he (z : ℝ) : (∫ ξ, ‖Function.uncurry (diffJoint ρ i u) (z,ξ)‖) = diffForm ρ i u z := by
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (diffJoint_nonneg _ _ _ _ _)]
    exact (diffJoint_spatial ρ i u z).2
  simp_rw [he]

theorem diff_integrable_iff (hp : 0 < ρ) (hq : ρ < 1) (i : Fin d) (u : CField d) :
    Integrable (diffForm ρ i u) ↔ Integrable (dirDensity ρ i u) := by
  rw [← diffJoint_iff,integrable_prod_iff' (diffJoint_meas _ _ _)]
  have hi : ∀ᵐ ξ ∂volume, Integrable (fun z => Function.uncurry (diffJoint ρ i u) (z,ξ)) :=
    .of_forall fun ξ => (diffJoint_scalar hp hq i u ξ).1
  rw [and_iff_right hi]
  have he (ξ : Space d) :
      (∫ z, ‖Function.uncurry (diffJoint ρ i u) (z,ξ)‖) = diffConst ρ * dirDensity ρ i u ξ := by
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (diffJoint_nonneg _ _ _ _ _)]
    exact (diffJoint_scalar hp hq i u ξ).2
  simp_rw [he]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (diffConst_pos hp hq).ne') _

theorem diff_integral (hp : 0 < ρ) (hq : ρ < 1) {i : Fin d} {u : CField d}
    (hi : Integrable (diffForm ρ i u)) :
    (∫ z, diffForm ρ i u z) = diffConst ρ * ∫ ξ, dirDensity ρ i u ξ := by
  have he : diffForm ρ i u = fun z => ∫ ξ, diffJoint ρ i u z ξ :=
    funext fun z => (diffJoint_spatial _ _ _ z).2.symm
  rw [he,integral_integral_swap ((diffJoint_iff ρ i u).mpr hi),← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ξ => (diffJoint_scalar hp hq i u ξ).2)

end FLRW
