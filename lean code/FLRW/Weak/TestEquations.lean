import FLRW.Weak.CutEquivalence
import FLRW.Weak.TestIntegral
import FLRW.Weak.PairSource

/-! Apply the paired fundamental theorem to a compact spacetime test. -/
noncomputable section
open Set MeasureTheory Filter
namespace FLRW
variable {d : ℕ} {R : ℝ} {ψ : ST d → ℝ} {u : Path d}
  {f : ℝ → RField d} {M : Model d}

theorem interval_forward {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (h : LocallyIntegrableOn g forwardTime volume)
    {a b : ℝ} (ha : a ∈ forwardTime) (hb : b ∈ forwardTime) :
    IntervalIntegrable g volume a b :=
  intervalIntegrable_iff.mpr
    ((h.integrableOn_compact_subset (ordConnected_Ici.uIcc_subset ha hb) isCompact_uIcc).mono_set
      uIoc_subset_uIcc)

theorem WeakLaplace.inner_test {x y : RField d} (h : WeakLaplace x y)
    (hψ : Test ψ) (t : ℝ) :
    inner ℝ (hψ.slice t) y = inner ℝ (hψ.lap.slice t) x := by
  rw [Test.slice,Test.slice,spatial_inner,spatial_inner]
  exact (h _ (hψ.slice_smooth t) (hψ.slice_compact t)).symm

theorem Model.Integrated.test_first (hu : M.Integrated forwardTime u f)
    (h₁ : ContinuousOn (fun t => (u t).1) forwardTime)
    (h₂ : ContinuousOn (fun t => (u t).2) forwardTime)
    (hψ : Test ψ) (hr : 0 ≤ R) (hR : Before ψ R) :
    (∫ t in (0:ℝ)..R, inner ℝ (hψ.dt.slice t) (u t).1 +
      inner ℝ (hψ.slice t) (u t).2) = 0 := by
  have hV : PrimitiveOn forwardTime (fun t => (u t).1) (fun t => (u t).2) :=
    ⟨h₁,fun _ _ ha hb => (h₂.mono (ordConnected_Ici.uIcc_subset ha hb)).intervalIntegrable,
      fun _ _ ha hb => (hu ha hb).1⟩
  have hp := (primitive_test (a := 0) (b := R) hψ.deriv_slice hψ.dt.continuous_slice).bilin
    ordConnected_Icc (innerSL ℝ) (hV.mono Icc_subset_Ici_self)
  refine (hp.eqn (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr)).trans ?_
  simp [(hψ.slice_endpoints hR).1,(hψ.slice_endpoints hR).2]

theorem Model.Integrated.test_second (hu : M.Integrated forwardTime u f)
    (h₁ : ContinuousOn (fun t => (u t).1) forwardTime)
    (h₂ : ContinuousOn (fun t => (u t).2) forwardTime)
    (hi : LocallyIntegrableOn f forwardTime volume)
    (hψ : Test ψ) (hr : 0 ≤ R) (hR : Before ψ R) :
    (∫ t in (0:ℝ)..R, inner ℝ (hψ.dt.slice t) (u t).2 +
      inner ℝ (hψ.lap.slice t) (M.speedSq t • (u t).1) +
      inner ℝ (hψ.slice t) (f t - M.potential t • (u t).1)) = 0 := by
  have hi' : IntervalIntegrable (fun t => f t - M.potential t • (u t).1) volume 0 R :=
    interval_forward (hi.sub ((M.potential_cont.smul h₁).locallyIntegrableOn measurableSet_Ici))
      (show (0:ℝ) ≤ 0 from le_rfl) hr
  refine (moving_pairing_source (innerSL ℝ) hr hψ.deriv_slice hψ.dt.continuous_slice
    hψ.lap.continuous_slice (h₂.mono Icc_subset_Ici_self)
    ((M.speedSq_cont.smul h₁).mono Icc_subset_Ici_self) hi' ?_).trans ?_
  · intro t ht y hy
    exact (hu ht.1 hy.1).2.inner_test hψ t
  · simp [(hψ.slice_endpoints hR).1,(hψ.slice_endpoints hR).2]

end FLRW
