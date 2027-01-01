import FLRW.Weak.TestEquations

/-! Restoration of all spacetime tests, and the L² form of variation of constants. -/
noncomputable section
open Set MeasureTheory Filter
namespace FLRW
variable {d : ℕ} {ψ : ST d → ℝ} {u : Path d} {M : Model d}
  {f : ℝ → RField d} {F : ℝ → ℝ → ℝ} {a : Amplitude d}

theorem Test.pair_integrable (hψ : Test ψ) {w : ℝ → RField d}
    (hw : LocallyIntegrableOn w forwardTime volume) {R : ℝ} (hr : 0 ≤ R) :
    IntervalIntegrable (fun t => inner ℝ (hψ.slice t) (w t)) volume 0 R :=
  interval_bilin_left (innerSL ℝ) hψ.continuous_slice.continuousOn
    (interval_forward hw (show (0:ℝ) ≤ 0 from le_rfl) hr)

theorem Model.Integrated.weak (hu : M.Integrated forwardTime u f)
    (h₁ : ContinuousOn (fun t => (u t).1) forwardTime)
    (h₂ : ContinuousOn (fun t => (u t).2) forwardTime)
    (hF : Measurable (Function.uncurry F)) (hf : ForceSection F u f)
    (hi : LocallyIntegrableOn f forwardTime volume) :
    WeakSystem M.speedSq (fun _ => 0) M.potential F u := by
  obtain ⟨U,hm,hU⟩ := section_of_cont h₁
  obtain ⟨G,_,hG⟩ := section_of_cont h₂
  have hS := force_section_rep hm hU hF hf hi
  refine ⟨U,G,hU,hG,hS.2.1,?_⟩
  intro ψ hψ
  obtain ⟨R,hr,hR,hdt,hl⟩ := hψ.time_bounds
  have hi₁ := h₁.locallyIntegrableOn (μ := volume) measurableSet_Ici
  have hi₂ := h₂.locallyIntegrableOn (μ := volume) measurableSet_Ici
  constructor
  · obtain ⟨h1,e1⟩ := hU.test_integral hψ.dt hr.le hdt
    obtain ⟨h2,e2⟩ := hG.test_integral hψ hr.le hR
    refine ⟨h1.add h2,?_⟩
    rw [integral_add h1 h2,e1,e2,← intervalIntegral.integral_add
      (hψ.dt.pair_integrable hi₁ hr.le) (hψ.pair_integrable hi₂ hr.le)]
    exact hu.test_first h₁ h₂ hψ hr.le hR
  · obtain ⟨h1,e1⟩ := hG.test_integral hψ.dt hr.le hdt
    obtain ⟨h2,e2⟩ := (hU.scale M.speedSq_cont).test_integral hψ.lap hr.le hl
    obtain ⟨h3,e3⟩ := (hS.sub (hU.scale M.potential_cont)).test_integral hψ hr.le hR
    have hz : LocallyIntegrableOn (fun t => f t - M.potential t • (u t).1)
        forwardTime volume :=
      hi.sub ((M.potential_cont.smul h₁).locallyIntegrableOn measurableSet_Ici)
    have i1 := hψ.dt.pair_integrable hi₂ hr.le
    have i2 : IntervalIntegrable (fun t => inner ℝ (hψ.lap.slice t)
        (M.speedSq t • (u t).1)) volume 0 R := hψ.lap.pair_integrable
      ((M.speedSq_cont.smul h₁).locallyIntegrableOn measurableSet_Ici) hr.le
    have i3 := hψ.pair_integrable hz hr.le
    have i12 : IntervalIntegrable (fun t => inner ℝ (hψ.dt.slice t) (u t).2 +
        inner ℝ (hψ.lap.slice t) (M.speedSq t • (u t).1)) volume 0 R := i1.add i2
    have h12 : IntegrableOn (fun z => G z * dtTest ψ z + M.speedSq z.1 * U z * lapTest ψ z)
        (future d) volume := h1.add h2
    have h0 : IntegralZero (fun z =>
        -(G z * dtTest ψ z + M.speedSq z.1 * U z * lapTest ψ z +
          (F z.1 (U z) - M.potential z.1 * U z) * ψ z)) := by
      refine ⟨((h1.add h2).add h3).neg,?_⟩
      rw [integral_neg,integral_add h12 h3,integral_add h1 h2,e1,e2,e3,
        ← intervalIntegral.integral_add i1 i2,← intervalIntegral.integral_add i12 i3,
        hu.test_second h₁ h₂ hi hψ hr.le hR,neg_zero]
    apply h0.congr
    intro z _
    dsimp only
    ring

theorem Model.weak_iff_primitive
    (h₁ : ContinuousOn (fun t => (u t).1) forwardTime)
    (h₂ : ContinuousOn (fun t => (u t).2) forwardTime)
    (hF : Measurable (Function.uncurry F)) (hf : ForceSection F u f)
    (hi : LocallyIntegrableOn f forwardTime volume)
    (hs : ∀ t ∈ forwardTime, M.Spectral t (a t) (u t))
    (hc : ContinuousOn a forwardTime)
    (hg : LocallyIntegrableOn (fun t => M.source t (f t)) forwardTime volume) :
    WeakSystem M.speedSq (fun _ => 0) M.potential F u ↔
      PrimitiveOn forwardTime a (fun t => M.source t (f t)) := by
  rw [← Model.all_cut_variation ordConnected_Ici (Subset.refl _) hs hc
    (fun _ _ hx hy => interval_forward hg hx hy)]
  exact ⟨fun h => h.cut_equation h₁ h₂ hf hi,fun h =>
    (Model.integrated_of_cut ordConnected_Ici (Subset.refl _) h₁ h₂
      (fun _ _ hx hy => interval_forward hi hx hy) h).weak h₁ h₂ hF hf hi⟩

end FLRW
