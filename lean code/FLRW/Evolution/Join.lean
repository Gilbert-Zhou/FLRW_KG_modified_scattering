import FLRW.Evolution.Coordinates

/-! Pasting solutions at a common trace, in the original Sobolev topology. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace FLRW.Model.Trajectory
variable {d : ℕ} {M : Model d} {s r l m b : ℝ} {I J : Set ℝ} {a v : Amplitude d}

lemma congr (ha : M.Trajectory s r I a) (he : EqOn v a I) : M.Trajectory s r I v := by
  refine ⟨ha.regular,ha.sub,ha.conn,ha.path.congr he,?_⟩
  intro x y hx hy
  have h : EqOn (fun t => M.rhs t (v t)) (fun t => M.rhs t (a t)) I :=
    fun t ht => congrArg (M.rhs t) (he ht)
  rw [intervalIntegral.integral_congr (h.mono (ha.conn.uIcc_subset hx hy)),he hx,he hy,
    ha.eq hx hy]

lemma union (ha : M.Trajectory s r I a) (hv : M.Trajectory s r J a)
    (hl : IsClosed I) (hr : IsClosed J) (hi : m ∈ I) (hj : m ∈ J)
    (hc : OrdConnected (I ∪ J)) : M.Trajectory s r (I ∪ J) a := by
  let hw := coerciveWeight_of_pos (d := d) (ha.regular.pos M) r
  have hm : ∀ t ∈ I ∪ J, InH s r (a t) := fun _ ht => ht.elim
    (fun hx => ha.mem hx) (fun hx => hv.mem hx)
  have cl := (onTimeSet_iff_coords hw (fun _ ht => ha.mem ht)).mp ha.path
  have cr := (onTimeSet_iff_coords hw (fun _ ht => hv.mem ht)).mp hv.path
  have hpath := (onTimeSet_iff_coords hw hm).mpr (cl.union_of_isClosed cr hl hr)
  refine ⟨ha.regular,union_subset ha.sub hv.sub,hc,hpath,?_⟩
  have eq (x : ℝ) (hx : x ∈ I ∪ J) :
      IntervalIntegrable (fun t => M.rhs t (a t)) volume m x ∧
      (∫ t in m..x, M.rhs t (a t)) = a x - a m := by
    rcases hx with hx | hx
    · exact ⟨ha.integral hi hx,ha.eq hi hx⟩
    · exact ⟨hv.integral hj hx,hv.eq hj hx⟩
  intro x y hx hy
  have he := intervalIntegral.integral_add_adjacent_intervals (eq x hx).1.symm (eq y hy).1
  rw [← he,intervalIntegral.integral_symm, (eq x hx).2,(eq y hy).2]
  abel

theorem join (ha : M.Trajectory s r (Icc l m) a) (hv : M.Trajectory s r (Icc m b) v)
    (hl : l ≤ m) (hr : m ≤ b) (he : a m = v m) :
    ∃ w, M.Trajectory s r (Icc l b) w ∧ EqOn w a (Icc l m) ∧ EqOn w v (Icc m b) := by
  let w : Amplitude d := fun y => if y ≤ m then a y else v y
  have h1 : EqOn w a (Icc l m) := fun _ ht => if_pos ht.2
  have h2 : EqOn w v (Icc m b) := by
    intro t ht
    rcases ht.1.eq_or_lt with ht | ht
    · subst t
      simp only [w,if_pos le_rfl,he]
    · exact if_neg (not_le_of_gt ht)
  refine ⟨w,?_,h1,h2⟩
  rw [← Icc_union_Icc_eq_Icc hl hr]
  apply (ha.congr h1).union (hv.congr h2) isClosed_Icc isClosed_Icc
    (show m ∈ Icc l m from ⟨hl,le_rfl⟩) ⟨le_rfl,hr⟩
  rw [Icc_union_Icc_eq_Icc hl hr]
  exact ordConnected_Icc

end FLRW.Model.Trajectory
