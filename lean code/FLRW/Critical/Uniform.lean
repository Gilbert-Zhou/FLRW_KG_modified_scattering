import FLRW.Critical.Cuts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set Filter Topology Real
namespace FLRW

lemma uniform_of_error {X F : Type*} [NormedAddCommGroup F] {I : Set X}
    {U : ℕ → X → F} {u : X → F} {D : ℕ → ℝ}
    (ht : Tendsto D atTop (𝓝 0)) (h : ∀ᶠ n in atTop, ∀ x ∈ I, ‖u x - U n x‖ ≤ D n) :
    TendstoUniformlyOn U u atTop I := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [h,ht.eventually (gt_mem_nhds he)] with n hn hn'
  intro x hx
  rw [dist_eq_norm]
  exact (hn x hx).trans_lt hn'

namespace Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

theorem Trajectory.lower (h : M.Trajectory s r I a) (hb : Suborder d s b) (q : ℝ) :
    M.Trajectory b q I a :=
  ⟨h.regular.lower hb,h.sub,h.conn,
    ⟨fun _ ht => (h.mem ht).lower hb.2 q,fun _ ht => ((h.limit ht).lower hb.2 q).tends⟩,h.eq⟩

namespace CriticalEstimates
variable {E : M.CriticalEstimates s b η} {W : CField d} {δ : ℝ} {V : ℕ → Amplitude d}

lemma tail_limit (E : M.CriticalEstimates s b η) (L δ : ℝ) (hr : r ≤ b) :
    Tendsto (fun n : ℕ => E.tailSize L δ r n) atTop (𝓝 0) :=
  exp_tail_nat (E.rate.margin_pos.trans_le (E.rate.margin_le E.spos hr)) _

namespace CutLimit
variable (h : E.CutLimit L δ W V a)
include h

lemma mem (hx : 0 ≤ x) : InH b 0 (a x) := by
  have hh := (h.error hx ⟨E.bpos.le,le_rfl⟩).1.add
    ((h.cuts.data.high hx).1.mono E.sub.2.le le_rfl)
  rwa [sub_add_cancel] at hh

lemma traj_eventual (y : ℝ) : ∀ᶠ n in atTop, M.Trajectory b 0 (Icc 0 y) (V n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)] with n hn
  exact ((h.cuts.cut n).trunc.traj.lower E.sub 0).mono (Icc_subset_Icc_right hn) ordConnected_Icc

theorem uniform (y : ℝ) (w : CoerciveWeight d b 0) :
    TendstoUniformlyOn (fun n t => hCoord w (V n t)) (fun t => hCoord w (a t)) atTop (Icc 0 y) := by
  apply uniform_of_error (E.tail_limit L δ (le_refl b))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y),
    h.traj_eventual y] with n hn hi
  intro t ht
  have hx := h.mem ht.1
  have hv := hi.mem ht
  rw [hCoord_eq _ hx,hCoord_eq _ hv,← coord_sub hx hv,norm_coord]
  exact (h.close (n := n) (x := t) ⟨ht.1,ht.2.trans hn⟩ ⟨E.bpos.le,le_rfl⟩).2

lemma path (y : ℝ) : (H d b 0).OnTimeSet (Icc 0 y) a := by
  let w := coerciveWeight_of_pos (d := d) E.bpos 0
  apply (onTimeSet_iff_coords (I := Icc 0 y) (a := a) w (fun _ ht => h.mem ht.1)).mpr
  apply (h.uniform y w).continuousOn
  exact ((h.traj_eventual y).mono fun _ hn => (hn.coord_primitive w).cont).frequently

theorem strong (hx : 0 ≤ x) : HTendsto b 0 (fun n => V n x) atTop (a x) := by
  let w := coerciveWeight_of_pos (d := d) E.bpos 0
  have ht := right_mem_Icc.mpr hx
  exact (hTendsto_iff w (h.mem hx) ((h.traj_eventual x).mono fun _ hn => hn.mem ht)).mpr
    ((h.uniform x w).tendsto_at ht)

theorem peak (hx : 0 ≤ x) : M.Peaks L x (a x) := by
  have ht := size_limit E.regular_b hx (Y := fun _ : ℕ => x)
    (tendsto_const_nhdsWithin (show x ∈ forwardTime from hx)) (h.strong hx)
  apply Peaks.of_le E.regular_b hx (h.mem hx)
  apply le_of_tendsto ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
  exact ((h.cuts.cut n).trunc.peak.atTime ⟨hx,hn⟩).le

end CutLimit
end CriticalEstimates
end Model
end FLRW
