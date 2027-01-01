import FLRW.WeakTools

/-! Time and spatial derivatives preserve smoothness and compact support in the open future. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace FLRW
variable {d : ℕ} {ψ : ST d → ℝ}

def diffST (w : ST d) (ψ : ST d → ℝ) (z : ST d) := fderiv ℝ ψ z w

theorem Test.direction (h : Test ψ) (w : ST d) : Test (diffST w ψ) :=
  ⟨(contDiff_infty_iff_fderiv.mp h.1).2.clm_apply contDiff_const,
    h.2.1.fderiv_apply ℝ w, (tsupport_fderiv_apply_subset ℝ w).trans h.2.2⟩

theorem Test.dt_eq (h : Test ψ) : dtTest ψ = diffST (1,0) ψ := by
  funext z
  have h1 : HasDerivAt (fun y => (y,z.2)) ((1,0) : ST d) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _)
  exact (((h.1.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt z.1 h1).deriv

theorem Test.dt (h : Test ψ) : Test (dtTest ψ) := by
  rw [h.dt_eq]
  exact h.direction _

theorem Test.spatial (h : Test ψ) (t : ℝ) (i : Fin d) :
    partialR i (fun x => ψ (t,x)) = fun x => diffST (0,axis i) ψ (t,x) := by
  funext x
  let L : Space d →L[ℝ] ST d := (0 : Space d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have hL : HasFDerivAt (fun y : Space d => (t,y)) L x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id _)
  have hh := (((h.1.differentiable (by simp)) (t,x)).hasFDerivAt.comp x hL).fderiv
  exact congrArg (fun A : Space d →L[ℝ] ℝ => A (axis i)) hh

theorem Test.lap_eq (h : Test ψ) : lapTest ψ = fun z =>
    ∑ i : Fin d, diffST (0,axis i) (diffST (0,axis i) ψ) z := by
  funext z
  unfold lapTest laplacian
  apply Finset.sum_congr rfl
  intro i _
  rw [h.spatial,(h.direction _).spatial]

theorem Test.lap (h : Test ψ) : Test (lapTest ψ) := by
  rw [h.lap_eq]
  have hs : Function.support (fun z => ∑ i : Fin d,
      diffST (0,axis i) (diffST (0,axis i) ψ) z) ⊆ tsupport ψ := by
    intro z hz
    by_contra hnot
    apply hz
    apply Finset.sum_eq_zero
    intro i _
    apply image_eq_zero_of_notMem_tsupport
    exact fun hx => hnot (tsupport_fderiv_apply_subset ℝ (0,axis i)
      (tsupport_fderiv_apply_subset ℝ (0,axis i) hx))
  exact ⟨ContDiff.sum fun i _ => ((h.direction _).direction _).1,
    HasCompactSupport.of_support_subset_isCompact h.2.1 hs,
    (closure_minimal hs (isClosed_tsupport ψ)).trans h.2.2⟩

theorem Test.slice_smooth (h : Test ψ) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => ψ (t,x)) := h.1.comp (contDiff_const.prodMk contDiff_id)

theorem Test.slice_compact (h : Test ψ) (t : ℝ) : HasCompactSupport (fun x => ψ (t,x)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport ψ) from h.2.1).image continuous_snd) ?_
  intro x hx
  exact ⟨(t,x),subset_tsupport ψ hx,rfl⟩

theorem Test.slice_mem (h : Test ψ) (t : ℝ) :
    MemLp (fun x => ψ (t,x)) 2 volume :=
  (h.slice_smooth t).continuous.memLp_of_hasCompactSupport (h.slice_compact t)

def Test.slice (h : Test ψ) (t : ℝ) : RField d := (h.slice_mem t).toLp _

theorem Test.slice_ae (h : Test ψ) (t : ℝ) :
    h.slice t =ᵐ[volume] fun x => ψ (t,x) := (h.slice_mem t).coeFn_toLp

end FLRW
