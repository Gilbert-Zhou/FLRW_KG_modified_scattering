import FLRW.LongRange.Acceleration

/-! The weak velocity equation now has a continuous scalar right side. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
open PDE.Analysis.Evolution
open scoped ContDiff
namespace FLRW.Probe
variable {d : ℕ} {M : Model d} {u : Path d} {t : ℝ} (ψ : Probe d)

theorem velocity_cont (hu : M.EnergySolution u) : ContinuousOn (ψ.velocity u) forwardTime :=
  (innerSL ℝ ψ.vec).continuous.comp_continuousOn hu.c2

theorem position_deriv (hu : M.EnergySolution u) (ht : 0 < t) :
    HasDerivAt (ψ.position u) (ψ.velocity u t) t :=
  (innerSL ℝ ψ.vec).hasFDerivAt.comp_hasDerivAt t (hu.velocity.2 _ ht)

theorem velocity_weak (hu : M.EnergySolution u) (hp : M.p ≤ M.pc) :
    HasWeakTimeDerivativeOn (Ioi 0) (ψ.velocity u) (ψ.acceleration M u) := by
  have hv := ((ψ.velocity_cont hu).mono Ioi_subset_Ici_self).locallyIntegrableOn
    (μ := volume) measurableSet_Ioi
  have ha := ((ψ.acceleration_cont hu hp).mono Ioi_subset_Ici_self).locallyIntegrableOn
    (μ := volume) measurableSet_Ioi
  apply HasWeakTimeDerivativeOn.of_integral_smul_eq hv ha
  intro φ hφ hk hs
  have h1 := HasWeakTimeDerivativeOn.integrable_smul_test hv
    (contDiff_infty_iff_deriv.mp hφ).2.continuous hk.deriv (tsupport_deriv_subset.trans hs)
  have h2 := HasWeakTimeDerivativeOn.integrable_smul_test ha hφ.continuous hk hs
  rw [eq_neg_iff_add_eq_zero,← integral_add h1.integrableOn h2.integrableOn]
  exact ψ.test_acceleration hu hp hφ hk hs

theorem velocity_integral (hu : M.EnergySolution u) (hp : M.p ≤ M.pc) (ht : 0 ≤ t) :
    (∫ y in (0:ℝ)..t, ψ.acceleration M u y) = ψ.velocity u t - ψ.velocity u 0 := by
  have hw := (ψ.velocity_weak hu hp).mono (show Ioo 0 (t+1) ⊆ Ioi 0 from Ioo_subset_Ioi_self)
  have h : (0:ℝ) < t+1 := by linarith
  exact hw.integral_eq_sub_of_continuousOn h
    ((ψ.velocity_cont hu).mono Icc_subset_Ici_self)
    (((ψ.acceleration_cont hu hp).mono (show Icc 0 (t+1) ⊆ forwardTime from
      Icc_subset_Ici_self)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ⟨le_rfl,h.le⟩ ⟨ht,by linarith⟩

theorem velocity_deriv (hu : M.EnergySolution u) (hp : M.p ≤ M.pc) (ht : 0 < t) :
    HasDerivAt (ψ.velocity u) (ψ.acceleration M u t) t := by
  have h := ψ.acceleration_cont hu hp
  have hn := Ici_mem_nhds ht
  have hd := intervalIntegral.integral_hasDerivAt_right (forward_integrable h le_rfl ht.le)
    ⟨_,hn,h.aestronglyMeasurable measurableSet_Ici⟩ (h.continuousAt hn)
  apply (hd.const_add (ψ.velocity u 0)).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  rw [ψ.velocity_integral hu hp hy,add_sub_cancel]

end FLRW.Probe
