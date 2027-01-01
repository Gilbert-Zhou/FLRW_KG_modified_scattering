import FLRW.Evolution.Fixed

noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r C R x y : ℝ} {I J E : Set ℝ} {u : CField d}
  {a b : Amplitude d}

structure Trajectory (M : Model d) (s r : ℝ) (I : Set ℝ) (a : Amplitude d) : Prop where
  regular : M.Regular s
  sub : I ⊆ forwardTime
  conn : OrdConnected I
  path : (H d s r).OnTimeSet I a
  eq : ∀ {x y : ℝ}, x ∈ I → y ∈ I → (∫ t in x..y, M.rhs t (a t)) = a y - a x

lemma Fixed.initial (ha : M.Fixed s r R I (Iic x) u a) : a x = u :=
  (ha.eq x).trans (anchored_initial _ _ _)

lemma Fixed.limit (ha : M.Fixed s r R I E u a) (h : M.Window s r C R I)
    (hu : InH s r u) (y : ℝ) : HTendsto s r a (𝓝 y) (a y) := by
  have hh := anchored_strong (h.strong ha.cont ha.bound) E hu y
  exact (show anchored E u (M.cropped I a) = a from (funext ha.eq).symm) ▸ hh

lemma Fixed.traj (ha : M.Fixed s r R I E u a) (h : M.Window s r C R I)
    (hu : InH s r u) (hc : OrdConnected I) : M.Trajectory s r I a := by
  refine ⟨h.ctl.regular,h.sub,hc,⟨fun t _ => (ha.bound t).1,
    fun t _ => (ha.limit h hu t).tends.mono_left nhdsWithin_le_nhds⟩,?_⟩
  intro x y hx hy
  have he : EqOn (fun t => M.rhs t (a t)) (M.cropped I a) (uIcc x y) :=
    fun _ ht => (indicator_of_mem (hc.uIcc_subset hx hy ht) (fun t => M.rhs t (a t))).symm
  rw [intervalIntegral.integral_congr he,ha.eq y,ha.eq x]
  exact (anchored_sub (h.strong ha.cont ha.bound).low E u x y).symm

namespace Trajectory
variable (h : M.Trajectory s r I a)
include h

lemma mono (hs : J ⊆ I) (hc : OrdConnected J) : M.Trajectory s r J a :=
  ⟨h.regular,hs.trans h.sub,hc,⟨fun _ ht => h.path.1 _ (hs ht),
    fun _ ht => (h.path.2 _ (hs ht)).mono_left (nhdsWithin_mono _ hs)⟩,
    fun hx hy => h.eq (hs hx) (hs hy)⟩

lemma mem (hx : x ∈ I) : InH s r (a x) := h.path.1 _ hx

lemma limit (hx : x ∈ I) : HTendsto s r a (𝓝[I] x) (a x) :=
  ⟨h.mem hx,Eventually.mono self_mem_nhdsWithin (fun _ hz => h.mem hz),h.path.2 _ hx⟩

lemma continuous : ContinuousOn a I := fun _ hx => (h.limit hx).L2 (h.regular.pos M)
lemma norm_cont : ContinuousOn (fun t => hNorm s r (a t)) I :=
  fun _ hx => (h.limit hx).norm

lemma rhs_cont : ContinuousOn (fun t => M.rhs t (a t)) I := by
  intro x hx
  have ht : Tendsto id (𝓝[I] x) (𝓝[forwardTime] x) := tendsto_id.mono_right
    (nhdsWithin_mono _ h.sub)
  exact M.rhs_limit h.regular (h.sub hx) ht ⟨h.mem hx,le_add_of_nonneg_left zero_le_one⟩
    (h.limit hx).bound (h.continuous _ hx)

lemma integral (hx : x ∈ I) (hy : y ∈ I) :
    IntervalIntegrable (fun t => M.rhs t (a t)) volume x y :=
  (h.rhs_cont.mono (h.conn.uIcc_subset hx hy)).intervalIntegrable

lemma deriv (hx : x ∈ interior I) : HasDerivAt a (M.rhs x (a x)) x := by
  have hm := mem_interior_iff_mem_nhds.mp hx
  have hi := interior_subset hx
  have hd := intervalIntegral.integral_hasDerivAt_right (h.integral hi hi)
    ⟨_,hm,h.rhs_cont.aestronglyMeasurable h.conn.measurableSet⟩ (h.rhs_cont.continuousAt hm)
  apply (hd.const_add (a x)).congr_of_eventuallyEq
  filter_upwards [hm] with y hy
  rw [h.eq hi hy,add_sub_cancel]

end Trajectory
end FLRW.Model
