import FLRW.TensorTests
import PDE.Analysis.Evolution.Time.WeakDerivative.IntegralIdentity

/-! Recover the actual L²-valued fundamental theorem, including t=0,
from spacetime tests with support in the open future. -/
noncomputable section
open Filter MeasureTheory Topology Set
open PDE.Analysis.Evolution
open scoped ContDiff
namespace FLRW

variable {d : ℕ} {u : Path d} {c D V : ℝ → ℝ} {F : ℝ → ℝ → ℝ}

theorem WeakSystem.weak_velocity (hu : WeakSystem c D V F u)
    (hu₁ : ContinuousOn (fun t => (u t).1) forwardTime)
    (hu₂ : ContinuousOn (fun t => (u t).2) forwardTime) :
    HasWeakTimeDerivativeOn (Ioi 0) (fun t => (u t).1) (fun t => (u t).2) := by
  have h₁ := (hu₁.mono Ioi_subset_Ici_self).locallyIntegrableOn (μ := volume) measurableSet_Ioi
  have h₂ := (hu₂.mono Ioi_subset_Ici_self).locallyIntegrableOn (μ := volume) measurableSet_Ioi
  apply HasWeakTimeDerivativeOn.of_integral_smul_eq h₁ h₂
  intro φ hφ hc hs
  have hi₁ := HasWeakTimeDerivativeOn.integrable_smul_test h₁
    (contDiff_infty_iff_deriv.mp hφ).2.continuous hc.deriv (tsupport_deriv_subset.trans hs)
  have hi₂ := HasWeakTimeDerivativeOn.integrable_smul_test h₂ hφ.continuous hc hs
  apply eq_neg_of_add_eq_zero_left
  rw [← integral_add hi₁.integrableOn hi₂.integrableOn]
  apply field_eq_zero_of_tests
  intro ψ hψ hcψ
  dsimp only
  have hi : Integrable (fun t => deriv φ t • (u t).1 + φ t • (u t).2)
      (volume.restrict (Ioi (0:ℝ))) := (hi₁.add hi₂).integrableOn
  rw [← integral_inner hi]
  exact integrated_velocity hu hφ hc hs hψ hcψ _

theorem WeakSystem.velocity_integral (hu : WeakSystem c D V F u)
    (hu₁ : ContinuousOn (fun t => (u t).1) forwardTime)
    (hu₂ : ContinuousOn (fun t => (u t).2) forwardTime)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ t in a..b, (u t).2) = (u b).1 - (u a).1 := by
  let L := max a b + 1
  have haL : a ≤ L := by unfold L; linarith [le_max_left a b]
  have hbL : b ≤ L := by unfold L; linarith [le_max_right a b]
  have hL : 0 < L := by unfold L; linarith [le_max_left a b]
  have hw := (hu.weak_velocity hu₁ hu₂).mono (show Ioo 0 L ⊆ Ioi 0 from Ioo_subset_Ioi_self)
  exact hw.integral_eq_sub_of_continuousOn hL
    (hu₁.mono Icc_subset_Ici_self)
    ((hu₂.mono (show Icc 0 L ⊆ forwardTime from Icc_subset_Ici_self)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) ⟨ha,haL⟩ ⟨hb,hbL⟩

end FLRW
