import FLRW.Critical.BackwardStep

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {v' : Amplitude d} {n m : ℕ} {J : Set ℝ}

def backPeak := E.freePeak + M.changeCost b * E.backSum

lemma free_le_back : E.freePeak ≤ E.backPeak :=
  le_add_of_nonneg_right (mul_nonneg (M.changeCost_nonneg _) E.backSum_pos.le)

lemma backPeak_nonneg : 0 ≤ E.backPeak := E.freePeak_nonneg.trans E.free_le_back

def TailAt (L δ : ℝ) (W : CField d) (y x : ℝ) (u : CField d) : Prop :=
  ∀ r ∈ Icc 0 b, HBound r 0 (u-M.R x W) (E.tailSize L δ r x-E.tailSize L δ r (y+1))

def BackEstimate (L δ : ℝ) (W : CField d) (y : ℝ) : Prop :=
  ∀ {I : Set ℝ} {a : Amplitude d}, E.Truncated L δ W y I a →
    ∀ {x}, x ∈ I → x ≤ y → E.TailAt L δ W y x (a x)

structure Cut (L δ : ℝ) (W : CField d) (y : ℝ) (a : Amplitude d) : Prop where
  trunc : E.Truncated L δ W y (Icc 0 y) a
  tail : ∀ {x}, x ∈ Icc 0 y → E.TailAt L δ W y x (a x)

variable {E}

lemma Truncated.last_tail (h : E.Truncated L δ W y I a) (hx : x ∈ I)
    (hxy : x ≤ y) (h1 : y ≤ x+1) : E.TailAt L δ W y x (a x) :=
  fun _ hr => (h.last_step hx hxy h1 hr).mono
    (sub_le_sub (h.data.tail_anti hr.2 hxy) le_rfl)

lemma back_zero : E.BackEstimate L δ W 0 := by
  intro I a h x hx hxy
  have h0 : 0 ≤ x := h.traj.sub hx
  exact h.last_tail hx hxy (by linarith)

theorem Cut.next (h : E.Cut L δ W t v') : E.BackEstimate L δ W (t+1) := by
  intro I a h' x hx hxy
  rcases le_total t x with htx | hxt
  · exact h'.last_tail hx hxy (by linarith)
  have hi : x ∈ Icc 0 t := ⟨h'.traj.sub hx,hxt⟩
  intro r hr
  have h1 := h'.adjacent h.trunc hx hi hxt (by linarith) le_rfl hr
  have h2 := h1.add (h.tail hi r hr)
  rw [sub_add_sub_cancel] at h2
  exact h2.mono (le_of_eq (by ring))

lemma TailAt.error (h : E.TailAt L δ W y x u) (hd : E.EndData L δ W)
    (hr : r ∈ Icc 0 b) :
    HBound r 0 (u-M.R x W) (E.tailSize L δ r x) :=
  (h r hr).mono (sub_le_self _ (hd.tail_nonneg _ _))

theorem TailAt.improve (h : E.TailAt L δ W y x u) (hd : E.EndData L δ W) (hx : 0 ≤ x) :
    M.Peaks (E.backPeak*δ) x u := by
  have hr : b ∈ Icc 0 b := ⟨E.bpos.le,le_rfl⟩
  have hi := (h.error hd hr).mono (hd.tail_simple hr hx)
  refine ((hd.peaks hx).perturb E.regular_b hx
    ((hd.high hx).1.mono E.sub.2.le le_rfl) hi).mono ?_
  unfold backPeak
  exact le_of_eq (by ring)

end CriticalEstimates
end FLRW.Model
