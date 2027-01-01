import FLRW.WeakChange

/-! Equivalence of the two *distributional* equations on the positive half-line. -/
noncomputable section
open Set MeasureTheory Filter Topology

namespace FLRW
variable {d : ℕ}

theorem SectionRep.congr {u v : ℝ → RField d} {U : ST d → ℝ}
    (h : SectionRep u U) (he : EqOn u v forwardTime) : SectionRep v U := by
  refine ⟨h.1,h.2.1,?_⟩
  filter_upwards [h.2.2, ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))]
    with t ht hpos
  rw [← he (show t ∈ forwardTime from (show 0 < t from hpos).le)]
  exact ht

theorem WeakSystem.congr {u v : Path d} {c D V : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hu : WeakSystem c D V F u) (he : EqOn u v forwardTime) : WeakSystem c D V F v := by
  obtain ⟨U,G,hU,hG,hF,h⟩ := hu
  exact ⟨U,G,hU.congr (fun _ ht => congrArg Prod.fst (he ht)),
    hG.congr (fun _ ht => congrArg Prod.snd (he ht)),hF,h⟩

namespace Model
variable (M : Model d) {g : ℝ} {u v : Path d}

def unscale (v : Path d) : Path d := fun t => scalePair (-M.h) t (v t)

theorem unscale_v (u : Path d) : EqOn (M.unscale (M.v u)) u forwardTime :=
  fun _ ht => M.rescale_invert ht _

theorem v_unscale (v : Path d) : EqOn (M.v (M.unscale v)) v forwardTime := by
  intro t ht
  change scalePair M.h t (scalePair (-M.h) t (v t)) = _
  rw [scalePair_add _ _ ht, add_neg_cancel, scalePair_zero]

theorem force_unscale {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    M.N (T t ^ (-M.h) * x) = T t ^ (-M.h) * (T t ^ (-M.β) * M.N x) := by
  have he := M.force_scale ht (T t ^ (-M.h) * x)
  have hh : T t ^ M.h * (T t ^ (-M.h) * x) = x := by
    rw [← mul_assoc, ← Real.rpow_add (T_pos ht), add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hh] at he
  rw [he, ← mul_assoc, ← Real.rpow_add (T_pos ht), neg_add_cancel, Real.rpow_zero, one_mul]

theorem reduced_of_physical (h : M.Physical g u) : M.Reduced g (M.v u) := by
  unfold Physical at h
  unfold Reduced
  apply h.scale M.h
  · intro t _
    rw [M.damping_eq, add_zero]
  · intro t _
    unfold potential q
    ring
  · intro t ht x
    rw [mul_assoc, M.force_scale ht.le]
    ring

theorem physical_of_reduced (h : M.Reduced g v) : M.Physical g (M.unscale v) := by
  unfold Reduced at h
  unfold Physical
  apply h.scale (-M.h)
  · intro t _
    rw [M.damping_eq]
    ring
  · intro t _
    rw [M.damping_eq]
    unfold potential q
    ring
  · intro t ht x
    rw [M.force_unscale ht.le]
    ring

theorem rescale_iff (g : ℝ) (u : Path d) :
    M.Physical g u ↔ M.Reduced g (M.v u) := by
  refine ⟨M.reduced_of_physical,fun h => ?_⟩
  exact WeakSystem.congr (M.physical_of_reduced h) (M.unscale_v u)

theorem unscale_iff (g : ℝ) (v : Path d) :
    M.Reduced g v ↔ M.Physical g (M.unscale v) := by
  refine ⟨M.physical_of_reduced,fun h => ?_⟩
  exact WeakSystem.congr (M.reduced_of_physical h) (M.v_unscale v)

end Model
end FLRW
