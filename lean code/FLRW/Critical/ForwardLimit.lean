import FLRW.Critical.ForwardGlobal
import FLRW.Critical.Exponential

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z : ℝ}
namespace CriticalEstimates

structure Outgoing (L δ : ℝ) (a : Amplitude d) (W : CField d) : Prop where
  path : E.Forward L δ forwardTime a
  bound : HBound b 0 W ((E.fwdSum+1)*δ)
  tail : ∀ x ≥ (0:ℝ), ∀ z ∈ Icc 0 x, ∀ r ∈ Icc 0 b,
    HBound r 0 (M.R z W-M.R (z-x) (a x))
      (E.fwdSum * δ * L^(M.k*(1-r/s)) * exp (-(M.ρ s r-2*η)*x))

variable {E}

lemma Forward.limit (h : E.Forward L δ forwardTime a) : ∃ W, E.Outgoing L δ a W := by
  let f : ℕ → CField d := fun n => M.R (-(n:ℝ)) (a n)
  have hp := E.rate.margin_pos.trans_le (E.rate.margin_le_two E.spos E.bpos.le)
  have hc : ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ‖f m-f n‖ ≤
      E.fwdSum * δ * L^(M.k*(1-0/s)) * exp (-(M.ρ s 0-2*η)*n) := by
    refine .of_forall ?_
    intro n m hm
    have hx : 0 ≤ (n:ℝ) := by positivity
    have hy : 0 ≤ (m:ℝ) := by positivity
    have h1 := h.telescope hx hy (Nat.cast_le.mpr hm) ⟨le_rfl,hx⟩
      (show (0:ℝ) ∈ Icc 0 b from ⟨le_rfl,E.bpos.le⟩)
    simpa only [zero_sub,hNorm_basic,f] using h1.2
  obtain ⟨W,hw⟩ := exp_limit hp hc
  have hn (n : ℕ) : HBound b 0 (f n) ((E.fwdSum+1)*δ) :=
    h.renormalized (show 0 ≤ (n:ℝ) by positivity)
  have hW := hBound_of_tendsto hw hn
  refine ⟨W,h,hW,?_⟩
  intro x hx z hz r hr
  have hK := hW.sup E.sub.1
  have hR := M.R_limit_L2 (t := z) tendsto_const_nhds hw hK.1 hK.2
    (.of_forall fun n => (hn n).sup E.sub.1)
  apply hBound_closed (hR.sub_const (M.R (z-x) (a x)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn'
  change x ≤ (n:ℝ) at hn'
  change HBound _ _ (M.R z (M.R (-(n:ℝ)) (a n)) - _) _
  rw [M.R_add,← sub_eq_add_neg]
  exact h.telescope hx (hx.trans hn') hn' hz hr

lemma Outgoing.removed (h : E.Outgoing L δ a W) (hx : 0 ≤ x) :
    HBound b 0 (M.R (-x) (a x)-W)
      (E.fwdSum * δ * L^(M.k*(1-b/s)) * exp (-(M.ρ s b-2*η)*x)) := by
  have hi := (h.tail x hx 0 ⟨le_rfl,hx⟩ b ⟨E.bpos.le,le_rfl⟩).neg
  simpa only [zero_sub,M.R_zero,neg_sub] using hi

theorem Outgoing.strong (h : E.Outgoing L δ a W) :
    HTendsto b 0 (fun t => M.R (-t) (a t)) atTop W := by
  have hp := E.rate.margin_pos.trans_le (E.rate.margin_le_two E.spos le_rfl)
  refine ⟨h.bound.1,?_,squeeze_zero' (.of_forall fun _ => hNorm_nonneg _ _ _) ?_
    (exp_tail hp (E.fwdSum * δ * L^(M.k*(1-b/s))))⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (h.path.renormalized ht).1
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (h.removed ht).2

end CriticalEstimates
end FLRW.Model
