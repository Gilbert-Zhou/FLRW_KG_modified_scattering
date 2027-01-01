import FLRW.Weak.Intervals

/-! Compact-interval weak formulation. All smooth spacetime tests supported in
the open interval are allowed. The space integrals are the actual L² pairings. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FLRW
variable {d : ℕ} {l b : ℝ} {u : Path d} {f : ℝ → RField d} {M : Model d}

def Model.SegmentWeak (M : Model d) (l b : ℝ) (u : Path d) (f : ℝ → RField d) : Prop :=
  ∀ ψ : ST d → ℝ, ∀ h : Test ψ, (∀ z ∈ tsupport ψ, z.1 ∈ Ioo l b) →
    (∫ t in l..b, inner ℝ (h.dt.slice t) (u t).1 + inner ℝ (h.slice t) (u t).2) = 0 ∧
    (∫ t in l..b, inner ℝ (h.dt.slice t) (u t).2 +
      inner ℝ (h.lap.slice t) (M.speedSq t • (u t).1) +
      inner ℝ (h.slice t) (f t - M.potential t • (u t).1)) = 0

theorem Model.Integrated.segment_weak (hu : M.Integrated (Icc l b) u f)
    (hl : 0 ≤ l) (hb : l ≤ b)
    (h₁ : ContinuousOn (fun t => (u t).1) (Icc l b))
    (h₂ : ContinuousOn (fun t => (u t).2) (Icc l b))
    (hi : LocallyIntegrableOn f (Icc l b) volume) :
    M.SegmentWeak l b u f := by
  intro ψ h hs
  have hz₁ := h.slice_zero (a := l) (fun x hx => lt_irrefl _ (hs (l,x) hx).1)
  have hz₂ := h.slice_zero (a := b) (fun x hx => lt_irrefl _ (hs (b,x) hx).2)
  have hp : Icc l b ⊆ forwardTime := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hl)
  constructor
  · have hV : PrimitiveOn (Icc l b) (fun t => (u t).1) (fun t => (u t).2) :=
      ⟨h₁,fun _ _ ha hb => (h₂.mono (ordConnected_Icc.uIcc_subset ha hb)).intervalIntegrable,
        fun _ _ ha hb => (hu ha hb).1⟩
    have hP := (primitive_test h.deriv_slice h.dt.continuous_slice).bilin
      ordConnected_Icc (innerSL ℝ) hV
    refine (hP.eqn (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb)).trans ?_
    simp [hz₁,hz₂]
  · have hi' : IntervalIntegrable (fun t => f t - M.potential t • (u t).1) volume l b :=
      local_interval ordConnected_Icc (hi.sub (((M.potential_cont.mono hp).smul h₁).locallyIntegrableOn
        measurableSet_Icc)) (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb)
    refine (moving_pairing_source (innerSL ℝ) hb h.deriv_slice h.dt.continuous_slice
      h.lap.continuous_slice h₂ ((M.speedSq_cont.mono hp).smul h₁) hi' ?_).trans ?_
    · intro t ht y hy
      exact (hu ht hy).2.inner_test h t
    · simp [hz₁,hz₂]

theorem test_tensor_time {φ : ℝ → ℝ} {ψ : Space d → ℝ}
    (ht : tsupport φ ⊆ Ioo l b) :
    ∀ z ∈ tsupport (tensorTest φ ψ), z.1 ∈ Ioo l b := by
  have he : tsupport (tensorTest φ ψ) ⊆ Prod.fst ⁻¹' (tsupport φ) :=
    closure_minimal (fun z hz => subset_tsupport φ (left_ne_zero_of_mul hz))
      ((isClosed_tsupport φ).preimage continuous_fst)
  exact fun _ hz => ht (he hz)

theorem tensor_slice {φ : ℝ → ℝ} {ψ : Space d → ℝ}
    (h : Test (tensorTest φ ψ)) (hφ : ContDiff ℝ ∞ φ)
    (hp : MemLp ψ 2 volume) (hq : MemLp (laplacian ψ) 2 volume) (t : ℝ) :
    h.slice t = φ t • hp.toLp ψ ∧
    h.dt.slice t = deriv φ t • hp.toLp ψ ∧
    h.lap.slice t = φ t • hq.toLp (laplacian ψ) := by
  refine ⟨?_,?_,?_⟩ <;> apply Lp.ext
  · filter_upwards [h.slice_ae t,Lp.coeFn_smul (φ t) (hp.toLp ψ),hp.coeFn_toLp]
      with x h1 h2 h3
    rw [h1,h2,Pi.smul_apply,h3]
    rfl
  · filter_upwards [h.dt.slice_ae t,Lp.coeFn_smul (deriv φ t) (hp.toLp ψ),hp.coeFn_toLp]
      with x h1 h2 h3
    rw [h1,h2,Pi.smul_apply,h3,dt_tensor hφ]
    rfl
  · filter_upwards [h.lap.slice_ae t,Lp.coeFn_smul (φ t) (hq.toLp _),hq.coeFn_toLp]
      with x h1 h2 h3
    rw [h1,h2,Pi.smul_apply,h3,lap_tensor]
    rfl

end FLRW
