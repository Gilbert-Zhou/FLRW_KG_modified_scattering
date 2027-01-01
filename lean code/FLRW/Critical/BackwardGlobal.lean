import FLRW.Critical.BackwardTail

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {v' : Amplitude d} {n m : ℕ} {J : Set ℝ}

variable {E}

theorem BackEstimate.bootstrap (h : E.BackEstimate L δ W y)
    (hd : E.EndData L δ W) (hl : E.backPeak*δ < L)
    (hx : x ∈ Icc 0 y) (ha : M.Trajectory s 0 (Icc x y) a) (hi : a y = M.R y W) :
    E.Truncated L δ W y (Icc x y) a := by
  have hy := hx.1.trans hx.2
  have h0 : M.amplitudeSize y (a y) ≤ L := by
    rw [hi]
    exact ((hd.peaks hy).le.trans (mul_le_mul_of_nonneg_right E.free_le_back hd.nonneg)).trans hl.le
  have h1 : ∀ t ∈ Icc x y, M.amplitudeSize t (a t) ≤ L := by
    apply bootstrap_backward ha.size_cont h0
    intro t ht hf
    have h2 := ha.mono (Icc_subset_Icc_left ht.1) ordConnected_Icc
    have h3 : E.Truncated L δ W y (Icc t y) a :=
      ⟨hd,h2,⟨fun _ hz => Peaks.of_le E.regular (h2.sub hz) (h2.mem hz) (hf _ hz)⟩,
        right_mem_Icc.mpr ht.2,hi⟩
    exact ((h h3 (left_mem_Icc.mpr ht.2) ht.2).improve hd (hx.1.trans ht.1)).le.trans_lt hl
  exact ⟨hd,ha,⟨fun _ ht => Peaks.of_le E.regular (ha.sub ht) (ha.mem ht) (h1 _ ht)⟩,
    right_mem_Icc.mpr hx.2,hi⟩

lemma BackEstimate.solve (h : E.BackEstimate L δ W y)
    (hd : E.EndData L δ W) (hl : E.backPeak*δ < L) (hy : 0 ≤ y) :
    ∃ a, E.Cut L δ W y a := by
  have hp := E.Qpos
  have hδ := hd.nonneg
  have hr : 0 ≤ E.Q*δ*exp (2*η*y) := by positivity
  obtain ⟨a,ha,hi⟩ := continue_backward E.regular E.beta (hd.high hy).1 hy hr (by
    intro t ht v hv hv'
    exact (h.bootstrap hd hl ht hv hv').high (left_mem_Icc.mpr ht.2) ht.2)
  have h1 := h.bootstrap hd hl (left_mem_Icc.mpr hy) ha hi
  exact ⟨a,h1,fun hx => h h1 hx hx.2⟩

lemma Cut.sharpen (h : E.Cut L δ W y a) (hd : E.EndData K δ W)
    (hk : E.backPeak*δ ≤ K) (hi : E.BackEstimate K δ W y) : E.Cut K δ W y a := by
  have ht : E.Truncated K δ W y (Icc 0 y) a :=
    ⟨hd,h.trunc.traj,⟨fun _ hx =>
      ((h.tail hx).improve h.trunc.data hx.1).mono hk⟩,h.trunc.last,h.trunc.terminal⟩
  exact ⟨ht,fun hx => hi ht hx hx.2⟩

theorem Sizing.cut (h : E.Sizing K ε) (hk : E.backPeak < K)
    (hδ : δ ≤ ε) (hu : HBound s 0 W δ) (n : ℕ) :
    ∃ a, E.Cut (K*δ) δ W n a := by
  have h1 := h.endData hδ hu
  have h2 : E.EndData (K*ε) δ W := ⟨hu,h1.sup.trans
    (mul_le_mul_of_nonneg_left hδ h.Kpos.le),h.small⟩
  have he := (mul_le_mul_of_nonneg_left hδ E.backPeak_nonneg).trans_lt
    (mul_lt_mul_of_pos_right hk h.pos)
  have he' := mul_le_mul_of_nonneg_right hk.le hu.nonneg
  suffices ∃ a, E.Cut (K*ε) δ W n a ∧ E.Cut (K*δ) δ W n a from
    this.imp (fun _ hh => hh.2)
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    obtain ⟨a,ha⟩ := back_zero.solve h2 he le_rfl
    exact ⟨a,ha,ha.sharpen h1 he' back_zero⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    obtain ⟨v,hv,hv'⟩ := ih
    obtain ⟨a,ha⟩ := BackEstimate.solve (y := (n:ℝ)+1) (Cut.next hv) h2 he (by positivity)
    exact ⟨a,ha,ha.sharpen h1 he' (Cut.next hv')⟩

end CriticalEstimates
end FLRW.Model
