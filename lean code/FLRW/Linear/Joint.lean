import FLRW.Linear.Oscillator

/-! Joint parameter regularity and evenness of the real forward and inverse symbols. -/
noncomputable section
open Set Filter Topology
namespace FLRW

theorem Plane.continuousOn_prod {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → Plane →L[ℝ] ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => (f x).prod (g x)) s := by
  let i := ContinuousLinearMap.inl ℝ ℝ ℝ
  let j := ContinuousLinearMap.inr ℝ ℝ ℝ
  have h : (fun x => (f x).prod (g x)) = fun x => i.comp (f x) + j.comp (g x) := by
    funext x
    ext <;> simp [i,j]
  rw [h]
  exact (continuousOn_const.clm_comp hf).add (continuousOn_const.clm_comp hg)

theorem continuous_frequency {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℝ → X → Y} {t : ℝ}
    (hf : ContinuousOn (fun z : ℝ × X => f z.1 z.2) (halfStrip X)) (ht : 0 ≤ t) :
    Continuous (f t) := by
  have h := hf.comp_continuous (show Continuous (fun ξ : X => (t,ξ)) from
    continuous_const.prodMk continuous_id) (fun _ => ht)
  exact h

namespace Model
variable {d : ℕ} (M : Model d) {t : ℝ}

theorem rootRatio_continuous :
    ContinuousOn (fun z : ℝ × Space d => M.rootRatio z.1 z.2) (halfStrip (Space d)) :=
  fun z hz => (M.rootRatio_continuousAt hz z.2).continuousWithinAt

theorem rootProduct_continuous :
    ContinuousOn (fun z : ℝ × Space d => M.rootProduct z.1 z.2) (halfStrip (Space d)) :=
  fun z hz => (M.rootProduct_continuousAt hz z.2).continuousWithinAt

theorem shift_continuous :
    ContinuousOn (fun z : ℝ × Space d => M.shift z.1 z.2) (halfStrip (Space d)) :=
  fun z hz => (M.shift_continuousAt hz z.2).continuousWithinAt

theorem recover_continuous :
    ContinuousOn (fun z : ℝ × Space d => M.recover z.1 z.2) (halfStrip (Space d)) := by
  have h := M.rootRatio_continuous.inv₀ fun z hz => (M.rootRatio_pos hz z.2).ne'
  exact Plane.continuousOn_prod (h.smul continuousOn_const)
    ((M.rootProduct_continuous.smul continuousOn_const).sub
      (M.shift_continuous.smul (h.smul continuousOn_const)))

theorem prepare_continuous :
    ContinuousOn (fun z : ℝ × Space d => M.prepare z.1 z.2) (halfStrip (Space d)) := by
  have h := M.rootProduct_continuous.inv₀ fun z hz => (M.rootProduct_pos hz z.2).ne'
  exact Plane.continuousOn_prod (M.rootRatio_continuous.smul continuousOn_const)
    (h.smul (continuousOn_const.add (M.shift_continuous.smul continuousOn_const)))

theorem evolve_continuous :
    ContinuousOn (fun z : ℝ × Space d => M.evolve z.1 z.2) (halfStrip (Space d)) :=
  M.recover_continuous.clm_comp M.normal_continuous

theorem identify_continuous :
    ContinuousOn (fun z : ℝ × Space d => M.identify z.1 z.2) (halfStrip (Space d)) :=
  M.terminal_continuous.clm_comp M.prepare_continuous

theorem continuous_evolve (ht : 0 ≤ t) : Continuous (M.evolve t) :=
  continuous_frequency (f := M.evolve) M.evolve_continuous ht

theorem continuous_identify (ht : 0 ≤ t) : Continuous (M.identify t) :=
  continuous_frequency (f := M.identify) M.identify_continuous ht

theorem evolve_neg (ht : 0 ≤ t) (ξ : Space d) : M.evolve t (-ξ) = M.evolve t ξ := by
  simp [evolve,recover,M.normal_neg ht]

theorem identify_neg (ht : 0 ≤ t) (ξ : Space d) : M.identify t (-ξ) = M.identify t ξ := by
  simp [identify,prepare,M.terminal_neg ht]

end Model
end FLRW
