import FLRW.Evolution.Gronwall
import FLRW.Evolution.Trajectory

/-! Two-sided comparison of actual trajectories, with no fixed-point ball
hypothesis in the uniqueness theorem. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Model.Trajectory
variable {d : ℕ} {M : Model d} {s r C R x y : ℝ} {I : Set ℝ} {a b : Amplitude d}

lemma bounded (ha : M.Trajectory s r I a) {J : Set ℝ} (hk : IsCompact J) (hj : J ⊆ I) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ J, HBound s r (a t) A := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (ha.norm_cont.mono hj)
  refine ⟨max 1 A,zero_lt_one.trans_le (le_max_left _ _),fun t ht => ⟨ha.mem (hj ht),?_⟩⟩
  have h := hA _ ht
  rw [Real.norm_eq_abs,abs_of_nonneg (hNorm_nonneg _ _ _)] at h
  exact h.trans (le_max_right _ _)

theorem compare (ha : M.Trajectory s r I a) (hb : M.Trajectory s r I b)
    (hc : M.RhsControl s r C) (hβ : 1 ≤ M.β)
    (hx : x ∈ I) (hy : y ∈ I)
    (hA : ∀ t ∈ uIcc x y, HBound s r (a t) R)
    (hB : ∀ t ∈ uIcc x y, HBound s r (b t) R) :
    ‖a y-b y‖ ≤ exp ((C*R^M.k)*|y-x|) * ‖a x-b x‖ := by
  let g := fun t => M.rhs t (a t)-M.rhs t (b t)
  have hs := ha.conn.uIcc_subset hx hy
  have ht := (ha.continuous.sub hb.continuous).mono hs
  have hd : ∀ t ∈ interior (uIcc x y), HasDerivAt (fun z => a z-b z) (g t) t :=
    fun _ h => (ha.deriv (interior_mono hs h)).sub (hb.deriv (interior_mono hs h))
  have hh : ∀ t ∈ interior (uIcc x y), ‖g t‖ ≤ C*R^M.k*‖a t-b t‖ := by
    intro t h
    have hi := interior_subset h
    have hp := ha.sub (hs hi)
    have hr := (hA _ hi).nonneg
    have hC := hc.pos
    refine (hc.lip hp (hA _ hi) (hB _ hi)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
      (fade_le hβ hp)) (norm_nonneg _)
  rcases le_total x y with hxy|hyx
  · rw [uIcc_of_le hxy] at ht hd hh
    rw [interior_Icc] at hd hh
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact forward_norm_le hxy ht hd hh
  · rw [uIcc_of_ge hyx] at ht hd hh
    rw [interior_Icc] at hd hh
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact backward_norm_le hyx ht hd hh

theorem unique (ha : M.Trajectory s r I a) (hb : M.Trajectory s r I b)
    (hβ : 1 ≤ M.β) (hx : x ∈ I) (he : a x = b x) : EqOn a b I := by
  intro y hy
  obtain ⟨C,hc⟩ := M.rhs_control ha.regular r
  have hs := ha.conn.uIcc_subset hx hy
  obtain ⟨A,_,hA⟩ := ha.bounded isCompact_uIcc hs
  obtain ⟨B,_,hB⟩ := hb.bounded isCompact_uIcc hs
  have h := ha.compare hb hc hβ hx hy (R := max A B)
    (fun t ht => (hA _ ht).mono (le_max_left _ _))
    (fun t ht => (hB _ ht).mono (le_max_right _ _))
  rw [he,sub_self,norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end FLRW.Model.Trajectory
