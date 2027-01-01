import FLRW.Critical.BackwardGlobal

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {v' : Amplitude d} {n m : ℕ} {J : Set ℝ}
variable {V : ℕ → Amplitude d}

structure Cuts (L δ : ℝ) (W : CField d) (V : ℕ → Amplitude d) : Prop where
  cut : ∀ n : ℕ, E.Cut L δ W n (V n)

variable {E}

lemma Cuts.data (h : E.Cuts L δ W V) : E.EndData L δ W := (h.cut 0).trunc.data

theorem Cuts.difference (h : E.Cuts L δ W V) (hx : x ∈ Icc 0 (n:ℝ))
    (hnm : n ≤ m) (hr : r ∈ Icc 0 b) :
    HBound r 0 (V m x - V n x) (E.tailSize L δ r ((n:ℝ)+1)-E.tailSize L δ r ((m:ℝ)+1)) := by
  induction m,hnm using Nat.le_induction with
  | base =>
    rw [sub_self,sub_self]
    exact ⟨inH_zero _ _,(hNorm_zero _ _).le⟩
  | succ m hnm ih =>
    have hm := (h.cut m).trunc
    have hm' := (h.cut (m+1)).trunc
    rw [Nat.cast_succ] at hm' ⊢
    have ht : x ≤ (m:ℝ) := hx.2.trans (Nat.cast_le.mpr hnm)
    have ht' : (m:ℝ) ≤ m+1 := by linarith
    have hh := hm'.adjacent hm ⟨hx.1,ht.trans ht'⟩ ⟨hx.1,ht⟩ ht ht' le_rfl hr
    have hh' := hh.add ih
    rw [sub_add_sub_cancel] at hh'
    exact hh'.mono (le_of_eq (by ring))

theorem Cuts.close (h : E.Cuts L δ W V) (hx : x ∈ Icc 0 (n:ℝ))
    (hnm : n ≤ m) (hr : r ∈ Icc 0 b) :
    HBound r 0 (V m x - V n x) (E.tailSize L δ r n) :=
  (h.difference hx hnm hr).mono ((sub_le_self _ (h.data.tail_nonneg _ _)).trans
    (h.data.tail_anti hr.2 (le_add_of_nonneg_right zero_le_one)))

theorem Cuts.pointwise (h : E.Cuts L δ W V) : ∃ a : Amplitude d,
    ∀ x ≥ (0:ℝ), Tendsto (fun n => V n x) atTop (𝓝 (a x)) := by
  have hh (x : ℝ) (hx : 0 ≤ x) : ∃ u, Tendsto (fun n => V n x) atTop (𝓝 u) := by
    have hp := E.rate.margin_pos.trans_le (E.rate.margin_le E.spos E.bpos.le)
    apply exp_limit (D := E.backSum*δ*L^(M.k*(1-0/s))) hp
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
    intro m hnm
    have ht := (h.close (n := n) (x := x) ⟨hx,hn⟩ hnm (show (0:ℝ) ∈ Icc 0 b from
      ⟨le_rfl,E.bpos.le⟩)).2
    rwa [hNorm_basic] at ht
  choose! a ha using hh
  exact ⟨a,ha⟩

structure CutLimit (E : M.CriticalEstimates s b η) (L δ : ℝ) (W : CField d)
    (V : ℕ → Amplitude d) (a : Amplitude d) : Prop where
  cuts : E.Cuts L δ W V
  limit : ∀ x ≥ (0:ℝ), Tendsto (fun n => V n x) atTop (𝓝 (a x))

lemma CutLimit.close (h : E.CutLimit L δ W V a) (hx : x ∈ Icc 0 (n:ℝ))
    (hr : r ∈ Icc 0 b) : HBound r 0 (a x - V n x) (E.tailSize L δ r n) := by
  apply hBound_closed ((h.limit _ hx.1).sub_const _)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact h.cuts.close hx hm hr

lemma CutLimit.error (h : E.CutLimit L δ W V a) (hx : 0 ≤ x) (hr : r ∈ Icc 0 b) :
    HBound r 0 (a x-M.R x W) (E.tailSize L δ r x) := by
  apply hBound_closed ((h.limit _ hx).sub_const _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
  exact ((h.cuts.cut n).tail ⟨hx,hn⟩).error h.cuts.data hr

end CriticalEstimates
end FLRW.Model
