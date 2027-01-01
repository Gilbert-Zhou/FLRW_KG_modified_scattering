import FLRW.Weak.Generator
import FLRW.Weak.Primitive
import Mathlib.Topology.ContinuousMap.Compact

/-! Time integration in the sup norm on a closed frequency ball. -/
noncomputable section
open Set MeasureTheory
namespace FLRW

def cutSet (d N : ℕ) : Set (Space d) := Metric.closedBall 0 (N:ℝ)
theorem mem_cutSet {d N : ℕ} {ξ : Space d} : ξ ∈ cutSet d N ↔ ‖ξ‖ ≤ (N:ℝ) := by
  simp [cutSet]

instance (d N : ℕ) : CompactSpace (cutSet d N) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

abbrev BallMat (d N : ℕ) := C(↥(cutSet d N),Mat₂)

variable {d : ℕ} {A D : ℝ → Space d → Mat₂}

def ballCurve (N : ℕ) (A : ℝ → Space d → Mat₂) (t : ℝ) : BallMat d N :=
  ContinuousMap.mkD ((cutSet d N).domRestrict (A t)) 0

theorem ballCurve_cont (N : ℕ)
    (hc : ContinuousOn (fun z : ℝ × Space d => A z.1 z.2) (halfStrip (Space d))) :
    ContinuousOn (ballCurve N A) forwardTime :=
  ContinuousMap.continuousOn_mkD_restrict_of_uncurry A 0 (hc.mono fun _ hz => hz.1)

theorem ballCurve_apply (N : ℕ)
    (hc : ContinuousOn (fun z : ℝ × Space d => A z.1 z.2) (halfStrip (Space d)))
    {t : ℝ} (ht : 0 ≤ t) (ξ : cutSet d N) :
    ballCurve N A t ξ = A t ξ := by
  rw [ballCurve,ContinuousMap.mkD_of_continuousOn
    (continuous_frequency (f := A) hc ht).continuousOn]
  rfl

theorem primitive_of_evaluations {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u v : ℝ → E} (hu : ContinuousOn u forwardTime) (hv : ContinuousOn v forwardTime)
    (L : ι → E →L[ℝ] F) (he : ∀ x y, (∀ i, L i x = L i y) → x = y)
    (hd : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun s => L i (u s)) (L i (v t)) forwardTime t) :
    PrimitiveOn forwardTime u v := by
  have hi : ∀ ⦃a b⦄, a ∈ forwardTime → b ∈ forwardTime →
      IntervalIntegrable v volume a b :=
    fun _ _ h₁ h₂ => (hv.mono (ordConnected_Ici.uIcc_subset h₁ h₂)).intervalIntegrable
  refine ⟨hu,hi,?_⟩
  intro a b h₁ h₂
  have hsub := ordConnected_Ici.uIcc_subset h₁ h₂
  apply he
  intro i
  rw [map_sub,← (L i).intervalIntegral_comp_comm (hi h₁ h₂)]
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((L i).continuous.comp_continuousOn (hu.mono hsub)) ?_
    ((L i).continuous.comp_continuousOn (hv.mono hsub)).intervalIntegrable
  intro t ht
  have ht' : 0 ≤ t := hsub (Ioo_subset_Icc_self ht)
  exact (hd i t ht').mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht'))

theorem ballCurve_primitive (N : ℕ)
    (hc : ContinuousOn (fun z : ℝ × Space d => A z.1 z.2) (halfStrip (Space d)))
    (hd : ContinuousOn (fun z : ℝ × Space d => D z.1 z.2) (halfStrip (Space d)))
    (h : ∀ t ≥ (0 : ℝ), ∀ ξ x, HasDerivWithinAt (fun y => A y ξ x) (D t ξ x) forwardTime t) :
    PrimitiveOn forwardTime (ballCurve N A) (ballCurve N D) := by
  let L (p : (cutSet d N) × Plane) : BallMat d N →L[ℝ] Plane :=
    (ContinuousLinearMap.apply ℝ Plane p.2).comp (ContinuousMap.evalCLM ℝ p.1)
  refine primitive_of_evaluations (ballCurve_cont N hc) (ballCurve_cont N hd) L ?_ ?_
  · intro x y he
    exact ContinuousMap.ext (fun ξ => ContinuousLinearMap.ext (fun b => he (ξ,b)))
  · intro p t ht
    change HasDerivWithinAt (fun s => ballCurve N A s p.1 p.2)
      (ballCurve N D t p.1 p.2) forwardTime t
    rw [ballCurve_apply N hd ht]
    apply (h t ht p.1 p.2).congr
    · intro s hs
      rw [ballCurve_apply N hc hs]
    · rw [ballCurve_apply N hc ht]

namespace Model
variable (M : Model d)

theorem evolve_primitive (N : ℕ) :
    PrimitiveOn forwardTime (ballCurve N M.evolve) (ballCurve N M.dEvolve) :=
  ballCurve_primitive N M.evolve_continuous M.dEvolve_cont
    (fun _ ht ξ x => M.evolve_deriv ht ξ x)

theorem identify_primitive (N : ℕ) :
    PrimitiveOn forwardTime (ballCurve N M.identify) (ballCurve N M.dIdentify) :=
  ballCurve_primitive N M.identify_continuous M.dIdentify_cont
    (fun _ ht ξ x => M.identify_fixed_deriv ht ξ x)

end Model
end FLRW
