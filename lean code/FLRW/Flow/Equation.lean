import FLRW.Flow.Nonlinear

/-! The L² integral determines the integral in weighted coordinates and
hence the actual H^s time derivative, including the right derivative at 0. -/
noncomputable section
open Set Filter MeasureTheory
namespace FLRW
variable {d : ℕ} {M : Model d} {s r : ℝ} {u : Path d} {a : Amplitude d} {f : ℝ → RField d}

theorem onPath_localH (hw : CoerciveWeight d s r) (ha : (H d s r).OnPath a) :
    LocalH hw forwardTime a :=
  ⟨(ae_restrict_mem measurableSet_Ici).mono fun y hy => ha.1 y hy,
    (continuous_hCoord hw ha).locallyIntegrableOn measurableSet_Ici⟩

namespace Model

theorem AmplitudeEquation.flow (h : M.AmplitudeEquation s u a) (hf : M.ForceOf u f) :
    M.FlowIntegral a f := by
  obtain ⟨_,_,g,A,J,hg,hj⟩ := h
  have hgf : EqOn g f forwardTime := ForceOf.unique (M := M) (u := u)
    (fun t ht => (hg t ht).1) hf
  intro y hy
  have he : EqOn (M.slope f) (fun z => M.logRate z • A z) (uIcc 0 y) := by
    rw [uIcc_of_le hy]
    intro z hz
    have hA := (hg z hz.1).2.2.1
    rw [hgf hz.1] at hA
    dsimp only
    rw [slope,logForce,hA.unique_amp (M.source_linearAt (time_nonneg hz.1) _) (time_nonneg hz.1)]
  rw [intervalIntegral.integral_congr he]
  exact eq_sub_of_add_eq' (hj y hy).2.2.1.symm

theorem FlowIntegral.amplitudeEquation (hi : M.FlowIntegral a f)
    (hs : 1/2 ≤ s) (he : M.AmplitudeOf u a)
    (ha : (H d s 0).OnPath a) (hf : M.ForceOf u f)
    (hc : (H d (s-1/2) 0).OnPath (fun y => complexify (f y))) :
    M.AmplitudeEquation s u a := by
  let w := coerciveWeight_of_nonneg (d := d) (show 0 ≤ s by linarith)
  have hA := M.logForce_onPath hs hc
  have hg := M.slope_onPath hs hc
  have hj := continuous_hCoord w hA
  refine ⟨ha,he,f,M.logForce f,fun y => hCoord w (M.logForce f y),
    fun y hy => ⟨hf _ hy,hc.1 _ hy,M.source_linearAt (time_nonneg hy) _,
      hCoord_ae w (hA.1 y hy)⟩,?_⟩
  intro y hy
  refine ⟨forward_integrable (field_continuousOn hg (by linarith)) le_rfl hy,
    forward_integrable (M.logRate_cont.continuousOn.smul hj) le_rfl hy,
    by change a y = a 0 + ∫ z in (0:ℝ)..y, M.slope f z; rw [hi y hy,add_sub_cancel],
    ?_⟩
  have heq := ((onPath_localH w hg).integral_iff ordConnected_Ici
    (show (0:ℝ) ≤ 0 from le_rfl) hy (ha.1 y hy) (ha.1 0 le_rfl)).mp (hi y hy)
  have hje : EqOn (fun z => M.logRate z • hCoord w (M.logForce f z))
      (fun z => hCoord w (M.slope f z)) (uIcc 0 y) := by
    rw [uIcc_of_le hy]
    intro z hz
    dsimp only
    rw [slope,hCoord_eq w (InH.real_smul (hA.1 z hz.1) _),coord_real_smul (hA.1 z hz.1),
      hCoord_eq w (hA.1 z hz.1)]
  change ((∫ z in (0:ℝ)..y, M.logRate z • hCoord w (M.logForce f z) : CField d) :
    Space d → ℂ) =ᵐ[volume] _
  rw [intervalIntegral.integral_congr hje,heq,hCoord_eq w (ha.1 y hy),
    hCoord_eq w (ha.1 0 le_rfl),← coord_sub (ha.1 y hy) (ha.1 0 le_rfl)]
  exact coord_ae _

theorem FlowIntegral.C1 (hi : M.FlowIntegral a f)
    (hs : 1/2 ≤ s) (ha : (H d s 0).OnPath a)
    (hc : (H d (s-1/2) 0).OnPath (fun y => complexify (f y))) : HC1 s 0 a :=
  ⟨ha,M.slope f,M.slope_onPath hs hc,fun _ ht => hDeriv_of_integral
    (coerciveWeight_of_nonneg (by linarith : 0 ≤ s)) ha.1 (M.slope_onPath hs hc) hi ht⟩

theorem solves_iff_amplitudeEquation (hs : 1/2 ≤ s) (he : M.AmplitudeOf u a)
    (hf : M.ForceOf u f) (hc : (H d (s-1/2) 0).OnPath (fun y => complexify (f y))) :
    M.Solves s u ↔ M.AmplitudeEquation s u a := by
  have h := fun ha => solves_iff_integral hs he ha hf
    (real_continuousOn hc (sub_nonneg.mpr hs))
  constructor
  · intro hu
    have ha := (he.paths hs).mp hu.1
    exact ((h ha).mp hu).amplitudeEquation hs he ha hf hc
  · intro hi
    exact (h hi.1).mpr (hi.flow hf)

theorem AmplitudeEquation.orbit (hi : M.AmplitudeEquation s u a) (hs : 1/2 ≤ s)
    (hf : M.ForceOf u f) (hc : (H d (s-1/2) 0).OnPath (fun y => complexify (f y))) :
    M.Orbit s u a := by
  have hu := (solves_iff_amplitudeEquation hs hi.2.1 hf hc).mpr hi
  exact ⟨hu,hu.cauchyClass hs,M.reduced_of_physical hu.2,hi⟩

end Model
end FLRW
