import FLRW.Evolution.Gain
import FLRW.Evolution.Coordinates

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model.Trajectory
variable {d : ℕ} {M : Model d} {s r l b x y : ℝ} {I : Set ℝ} {a : Amplitude d}
  (h : M.Trajectory s r I a)
include h

lemma rhs_limit (hx : x ∈ I) : HTendsto s r (fun t => M.rhs t (a t))
    (𝓝[I] x) (M.rhs x (a x)) := by
  have ht : Tendsto id (𝓝[I] x) (𝓝[forwardTime] x) :=
    tendsto_id.mono_right (nhdsWithin_mono _ h.sub)
  exact M.rhs_strong h.regular (h.sub hx) ht
    ⟨h.mem hx,le_add_of_nonneg_left zero_le_one⟩ (h.limit hx).bound (h.continuous _ hx)

lemma rhs_path : (H d s r).OnTimeSet I (fun t => M.rhs t (a t)) :=
  ⟨fun _ hx => (h.rhs_limit hx).atLimit,fun _ hx => (h.rhs_limit hx).tends⟩

lemma coord_primitive (w : CoerciveWeight d s r) :
    PrimitiveOn I (fun t => hCoord w (a t)) (fun t => hCoord w (M.rhs t (a t))) := by
  have hc : ContinuousOn (fun t => hCoord w (M.rhs t (a t))) I :=
    fun _ ht => (h.rhs_limit ht).coord_limit w
  have hg : LocalH w I (fun t => M.rhs t (a t)) :=
    ⟨(ae_restrict_mem h.conn.measurableSet).mono fun _ ht => (h.rhs_limit ht).atLimit,
      hc.locallyIntegrableOn h.conn.measurableSet⟩
  exact ⟨fun _ ht => (h.limit ht).coord_limit w,fun _ _ hx hy =>
    (hc.mono (h.conn.uIcc_subset hx hy)).intervalIntegrable,
    fun _ _ hx hy => (hg.integral_iff h.conn hx hy (h.mem hy) (h.mem hx)).mp (h.eq hx hy)⟩

omit h in
theorem coord_deriv (ha : M.Trajectory s r (Icc l b) a) (w : CoerciveWeight d s r)
    (hx : x ∈ Icc l b) :
    HasDerivWithinAt (fun t => hCoord w (a t)) (hCoord w (M.rhs x (a x))) (Icc l b) x := by
  let f := fun t => hCoord w (M.rhs t (a t))
  let g := fun t => f (clampTime l b t)
  have hc : ContinuousOn f (Icc l b) := fun _ ht => (ha.rhs_limit ht).coord_limit w
  have hg : Continuous g := hc.comp_continuous (clampTime_cont l b)
    (fun t => clampTime_mem (hx.1.trans hx.2) t)
  have he : EqOn g f (Icc l b) := fun _ ht => congrArg f (clampTime_fixed ht)
  have hd := ((hg.integral_hasStrictDerivAt x x).hasDerivAt.const_add
    (hCoord w (a x))).hasDerivWithinAt (s := Icc l b)
  rw [he hx] at hd
  apply hd.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [intervalIntegral.integral_congr (he.mono (ordConnected_Icc.uIcc_subset hx hz)),
      (ha.coord_primitive w).eqn hx hz,add_sub_cancel]
  · simp

omit h in
lemma C1 (ha : M.Trajectory s r forwardTime a) : HC1 s r a :=
  ⟨ha.path,_,ha.rhs_path,fun _ ht => hDeriv_of_integral
    (coerciveWeight_of_pos (ha.regular.pos M) r) ha.path.1 ha.rhs_path
    (fun _ hy => ha.eq (show (0:ℝ) ≤ 0 from le_rfl) hy) ht⟩

end FLRW.Model.Trajectory
