import FLRW.Weak.Rows
import FLRW.Weak.Acceleration

/-! The cutoff identities recover both full rows as time integrals. -/
noncomputable section
open MeasureTheory Set Filter
namespace FLRW

variable {d : ℕ} {I : Set ℝ} {M : Model d} {a b : ℝ}
  {u : Path d} {F : ℝ → ℝ → ℝ} {f : ℝ → RField d}

theorem PrimitiveOn.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v f g : ℝ → E} (hu : PrimitiveOn I u f) (hv : PrimitiveOn I v g) :
    PrimitiveOn I (fun t => u t + v t) (fun t => f t + g t) := by
  refine ⟨hu.cont.add hv.cont,fun _ _ ha hb => (hu.integ ha hb).add (hv.integ ha hb),?_⟩
  intro a b ha hb
  rw [intervalIntegral.integral_add (hu.integ ha hb) (hv.integ ha hb),hu.eqn ha hb,hv.eqn ha hb]
  abel

theorem WeakSystem.cut_equation
    (hu : WeakSystem M.speedSq (fun _ => 0) M.potential F u)
    (h₁ : ContinuousOn (fun t => (u t).1) forwardTime)
    (h₂ : ContinuousOn (fun t => (u t).2) forwardTime)
    (hf : ForceSection F u f) (hi : LocallyIntegrableOn f forwardTime volume) (N : ℕ) :
    M.CutEquation forwardTime u f N := by
  have h1 := primitive_of_weak_time h₁ (h₂.locallyIntegrableOn measurableSet_Ici)
    (hu.weak_velocity h₁ h₂)
  have h2 := hu.primitive_acceleration h₁ h₂ M.speedSq_cont M.potential_cont hf hi
    (cutV N) (cutD N) (cutD_lap N)
  exact (M.cutEquation_iff ordConnected_Ici (Subset.refl _) u f N).mpr
    ((h1.map (cutU N)).add h2)

theorem interval_map {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) {g : ℝ → E} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => L (g t)) volume a b :=
  ⟨L.integrable_comp hg.1,L.integrable_comp hg.2⟩

theorem integrated_rows (N : ℕ) {X Y Z : ℝ → RField d}
    (hX : IntervalIntegrable X volume a b) (hY : IntervalIntegrable Y volume a b)
    (hZ : IntervalIntegrable Z volume a b)
    (h : (∫ t in a..b, cutU N (Y t) + (cutD N (X t) + cutV N (Z t))) =
      (cutU N (u b).1 + cutV N (u b).2) - (cutU N (u a).1 + cutV N (u a).2)) :
    cutoff N (dataFT ((u b).1 - (u a).1 - (∫ t in a..b, Y t),
      (u b).2 - (u a).2 - (∫ t in a..b, Z t))) = cutD N (∫ t in a..b, X t) := by
  have hx := interval_map (cutD N) hX
  have hy := interval_map (cutU N) hY
  have hz := interval_map (cutV N) hZ
  rw [intervalIntegral.integral_add hy (hx.add hz),intervalIntegral.integral_add hx hz,
    (cutU N).intervalIntegral_comp_comm hY,(cutD N).intervalIntegral_comp_comm hX,
    (cutV N).intervalIntegral_comp_comm hZ] at h
  rw [cut_data]
  simp only [map_sub]
  rw [← sub_add_cancel (cutD N (∫ t in a..b, X t)) (-(cutV N (∫ t in a..b, Z t))),
    sub_neg_eq_add,← neg_add_cancel_left (cutU N (∫ t in a..b, Y t))
      (cutD N (∫ t in a..b, X t) + cutV N (∫ t in a..b, Z t)),h]
  abel

namespace Model

def Integrated (M : Model d) (I : Set ℝ) (u : Path d) (f : ℝ → RField d) : Prop :=
  ∀ ⦃a b⦄, a ∈ I → b ∈ I →
    (∫ t in a..b, (u t).2) = (u b).1 - (u a).1 ∧
    WeakLaplace (∫ t in a..b, M.speedSq t • (u t).1)
      ((u b).2 - (u a).2 - (∫ t in a..b, f t - M.potential t • (u t).1))

theorem integrated_of_cut (hI : OrdConnected I) (hp : I ⊆ forwardTime)
    (h₁ : ContinuousOn (fun t => (u t).1) I) (h₂ : ContinuousOn (fun t => (u t).2) I)
    (hi : ∀ ⦃a b⦄, a ∈ I → b ∈ I → IntervalIntegrable f volume a b)
    (h : ∀ N, M.CutEquation I u f N) : M.Integrated I u f := by
  intro a b ha hb
  have hs := hI.uIcc_subset ha hb
  have hx : IntervalIntegrable (fun t => M.speedSq t • (u t).1) volume a b :=
    (((M.speedSq_cont.mono hp).smul h₁).mono hs).intervalIntegrable
  have hy : IntervalIntegrable (fun t => (u t).2) volume a b := (h₂.mono hs).intervalIntegrable
  have hz := (hi ha hb).sub (((M.potential_cont.mono hp).smul h₁).mono hs).intervalIntegrable
  have hh := (cut_laplacian_iff _ _ _).mp fun N =>
    integrated_rows (u := u) N hx hy hz (((M.cutEquation_iff hI hp u f N).mp (h N)).eqn ha hb)
  exact ⟨(sub_eq_zero.mp hh.1).symm,hh.2⟩

end Model
end FLRW
