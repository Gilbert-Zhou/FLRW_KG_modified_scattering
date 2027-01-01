import FLRW.Evolution.StrongStability

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model.Window
variable {d : ℕ} {M : Model d} {s r C R : ℝ} {v : CField d} {I E : Set ℝ} {b : Amplitude d}
  {X : Type*} {L : Filter X} [L.IsCountablyGenerated]
  {A : X → Amplitude d} {U : X → CField d}
  (h : M.Window s r C R I)
include h

lemma variation_tends (hi : OrdConnected I) (hb : M.Fixed s r R I E v b)
    (ha : ∀ᶠ n in L, M.Fixed s r R I E (U n) (A n))
    (ht : HTendsto s r U L v) :
    Tendsto (fun n => M.variation s r I (A n) b) L (𝓝 0) := by
  refine (hb.traj h ht.atLimit hi).variation_limit h.ctl h.int (fun t _ => hb.bound t) ?_ ?_
  · filter_upwards [ha,ht.near] with n hn hU
    exact ⟨hn.traj h hU hi,fun t _ => hn.bound t⟩
  intro t _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp (ht.L2 (h.ctl.regular.pos M))).const_mul 2
  rw [mul_zero] at hh
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (ha.mono fun _ hn => h.stability hn hb t) hh

theorem stable (hi : OrdConnected I) (hb : M.Fixed s r R I E v b)
    (ha : ∀ᶠ n in L, M.Fixed s r R I E (U n) (A n))
    (ht : HTendsto s r U L v) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L, ∀ t, hNorm s r (A n t - b t) < ε := by
  have hsum := ht.tends.add ((h.variation_tends hi hb ha ht).const_mul 2)
  rw [mul_zero,add_zero] at hsum
  intro ε hε
  filter_upwards [ha,ht.near,hsum.eventually (gt_mem_nhds hε)] with n hn hU he
  intro t
  have heq := anchored_bound (h.strong hn.cont hn.bound) (h.strong hb.cont hb.bound)
    hU ht.atLimit E t
  rw [← hn.eq t,← hb.eq t] at heq
  exact heq.2.trans_lt he

end FLRW.Model.Window
