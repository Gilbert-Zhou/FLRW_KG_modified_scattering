import FLRW.Weak.TimeAverage
import FLRW.Weak.Primitive

/-! Test an acceleration by a bounded operator B for which BΔ extends to L². -/
noncomputable section
open MeasureTheory Set Filter Topology
open PDE.Analysis.Evolution
open scoped ContDiff
namespace FLRW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {d : ℕ} {u : Path d} {c V : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
  {f : ℝ → RField d}

theorem primitive_of_weak_time {w g : ℝ → E} (hw : ContinuousOn w forwardTime)
    (hg : LocallyIntegrableOn g forwardTime volume)
    (h : HasWeakTimeDerivativeOn (Ioi 0) w g) : PrimitiveOn forwardTime w g := by
  refine ⟨hw,?_,?_⟩
  · intro a b ha hb
    exact intervalIntegrable_iff.mpr
      ((hg.integrableOn_compact_subset (ordConnected_Ici.uIcc_subset ha hb) isCompact_uIcc).mono_set
        uIoc_subset_uIcc)
  · intro a b ha hb
    let L := max a b + 1
    have haL : a ≤ L := by unfold L; linarith [le_max_left a b]
    have hbL : b ≤ L := by unfold L; linarith [le_max_right a b]
    have hL : 0 < L := lt_of_le_of_lt ha
      ((le_max_left a b).trans_lt (lt_add_of_pos_right _ one_pos))
    refine (h.mono (show Ioo 0 L ⊆ Ioi 0 from Ioo_subset_Ioi_self)).integral_eq_sub_of_continuousOn
      hL (hw.mono Icc_subset_Ici_self) ?_ ⟨ha,haL⟩ ⟨hb,hbL⟩
    exact (hg.integrableOn_compact_subset (show Icc 0 L ⊆ forwardTime from Icc_subset_Ici_self)
      isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem map_time_test {X Y Z : ℝ → RField d} {φ : ℝ → ℝ}
    (B D : RField d →L[ℝ] E)
    (hBD : ∀ w z, WeakLaplace w z → D w = B z)
    (hx : IntegrableOn (fun t => φ t • X t) (Ioi 0) volume)
    (hy : IntegrableOn (fun t => deriv φ t • Y t) (Ioi 0) volume)
    (hz : IntegrableOn (fun t => φ t • Z t) (Ioi 0) volume)
    (h : WeakLaplace (∫ t in Ioi (0:ℝ), φ t • X t)
      (-(∫ t in Ioi (0:ℝ), deriv φ t • Y t + φ t • Z t))) :
    (∫ t in Ioi (0:ℝ), deriv φ t • B (Y t)) =
      -(∫ t in Ioi (0:ℝ), φ t • (D (X t) + B (Z t))) := by
  have e := hBD _ _ h
  rw [integral_add hy hz,map_neg,map_add] at e
  simp_rw [smul_add,← map_smul]
  rw [integral_add (D.integrable_comp hx) (B.integrable_comp hz),
    D.integral_comp_comm hx,B.integral_comp_comm hy,B.integral_comp_comm hz,e]
  abel

theorem WeakSystem.primitive_acceleration (hu : WeakSystem c (fun _ => 0) V F u)
    (h₁ : ContinuousOn (fun t => (u t).1) forwardTime)
    (h₂ : ContinuousOn (fun t => (u t).2) forwardTime)
    (hc : ContinuousOn c forwardTime) (hV : ContinuousOn V forwardTime)
    (hf : ForceSection F u f) (hi : LocallyIntegrableOn f forwardTime volume)
    (B D : RField d →L[ℝ] E)
    (hBD : ∀ w z, WeakLaplace w z → D w = B z) :
    PrimitiveOn forwardTime (fun t => B (u t).2)
      (fun t => D (c t • (u t).1) + B (f t - V t • (u t).1)) := by
  have hX := (hc.smul h₁).locallyIntegrableOn (μ := volume) measurableSet_Ici
  have hY := h₂.locallyIntegrableOn (μ := volume) measurableSet_Ici
  have hZ : LocallyIntegrableOn (fun t => f t - V t • (u t).1) forwardTime volume :=
    hi.sub ((hV.smul h₁).locallyIntegrableOn measurableSet_Ici)
  have hG : LocallyIntegrableOn (fun t => D (c t • (u t).1) + B (f t - V t • (u t).1))
      forwardTime volume :=
    (D.locallyIntegrableOn_comp hX).add (B.locallyIntegrableOn_comp hZ)
  refine primitive_of_weak_time (B.continuous.comp_continuousOn h₂) hG
    (HasWeakTimeDerivativeOn.of_integral_smul_eq
      ((B.locallyIntegrableOn_comp hY).mono_set Ioi_subset_Ici_self)
      (hG.mono_set Ioi_subset_Ici_self) ?_)
  intro φ hφ hk hs
  have hx := HasWeakTimeDerivativeOn.integrable_smul_test (hX.mono_set Ioi_subset_Ici_self)
    hφ.continuous hk hs
  have hy := HasWeakTimeDerivativeOn.integrable_smul_test (hY.mono_set Ioi_subset_Ici_self)
    (contDiff_infty_iff_deriv.mp hφ).2.continuous hk.deriv (tsupport_deriv_subset.trans hs)
  have hz := HasWeakTimeDerivativeOn.integrable_smul_test (hZ.mono_set Ioi_subset_Ici_self)
    hφ.continuous hk hs
  exact map_time_test B D hBD hx.integrableOn hy.integrableOn hz.integrableOn
    (test_average_lap hφ hk hs hu hf hx.integrableOn (hy.add hz).integrableOn)

end FLRW
