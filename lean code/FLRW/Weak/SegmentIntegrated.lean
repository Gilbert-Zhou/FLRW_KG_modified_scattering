import FLRW.Weak.SegmentScalar

/-! Passage from scalar interior tests to the two time-integrated field rows. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FLRW
variable {d : ℕ} {l b : ℝ} {u : Path d} {f : ℝ → RField d} {M : Model d}

theorem inner_interval (p : RField d) {v : ℝ → RField d} {x y : ℝ}
    (hi : IntervalIntegrable v volume x y) :
    (∫ t in x..y, inner ℝ p (v t)) = inner ℝ p (∫ t in x..y, v t) :=
  (innerSL ℝ p).intervalIntegral_comp_comm hi

theorem Model.SegmentWeak.integrated (h : M.SegmentWeak l b u f) (hl : 0 ≤ l) (hb : l ≤ b)
    (h₁ : ContinuousOn (fun t => (u t).1) (Icc l b))
    (h₂ : ContinuousOn (fun t => (u t).2) (Icc l b))
    (hi : LocallyIntegrableOn f (Icc l b) volume) :
    M.Integrated (Icc l b) u f := by
  intro x y hx hy
  have hs := ordConnected_Icc.uIcc_subset hx hy
  have hp : Icc l b ⊆ forwardTime := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hl)
  let X := fun t => M.speedSq t • (u t).1
  let Z := fun t => f t - M.potential t • (u t).1
  have hX : ContinuousOn X (Icc l b) := (M.speedSq_cont.mono hp).smul h₁
  have hZ : LocallyIntegrableOn Z (Icc l b) volume :=
    hi.sub (((M.potential_cont.mono hp).smul h₁).locallyIntegrableOn measurableSet_Icc)
  have ix : IntervalIntegrable X volume x y := (hX.mono hs).intervalIntegrable
  have iz := local_interval ordConnected_Icc hZ hx hy
  have iv : IntervalIntegrable (fun t => (u t).2) volume x y := (h₂.mono hs).intervalIntegrable
  constructor
  · apply sub_eq_zero.mp
    apply field_eq_zero_of_tests
    intro ψ hc hk
    let p : MemLp ψ 2 volume := hc.continuous.memLp_of_hasCompactSupport hk
    have he := (h.tensor hl hc hk p (laplacian_mem hc hk)).1.primitive hb
      ((innerSL ℝ (p.toLp ψ)).continuous.comp_continuousOn h₁)
      (((innerSL ℝ (p.toLp ψ)).continuous.comp_continuousOn h₂).locallyIntegrableOn
        measurableSet_Icc)
    have hh := he.eqn hx hy
    rw [inner_interval _ iv] at hh
    dsimp only
    rw [inner_sub_right,inner_sub_right,hh,sub_self]
  · intro ψ hc hk
    let p : MemLp ψ 2 volume := hc.continuous.memLp_of_hasCompactSupport hk
    let q := laplacian_mem hc hk
    have h1 : LocallyIntegrableOn (fun t => inner ℝ (q.toLp _) (X t)) (Icc l b) volume :=
      ((innerSL ℝ (q.toLp _)).continuous.comp_continuousOn hX).locallyIntegrableOn measurableSet_Icc
    have h2 : LocallyIntegrableOn (fun t => inner ℝ (p.toLp _) (Z t)) (Icc l b) volume :=
      (innerSL ℝ (p.toLp _)).locallyIntegrableOn_comp hZ
    have he := (h.tensor hl hc hk p q).2.primitive hb
      ((innerSL ℝ (p.toLp ψ)).continuous.comp_continuousOn h₂) (h1.add h2)
    have hh := he.eqn hx hy
    rw [intervalIntegral.integral_add (local_interval ordConnected_Icc h1 hx hy)
      (local_interval ordConnected_Icc h2 hx hy),inner_interval _ ix,inner_interval _ iz] at hh
    rw [← spatial_inner q,← spatial_inner p,inner_sub_right,inner_sub_right]
    exact eq_sub_of_add_eq hh

end FLRW
