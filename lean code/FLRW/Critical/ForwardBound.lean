import FLRW.Critical.Increment
import FLRW.Critical.Peaks

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z : ℝ}
namespace CriticalEstimates

def fwdPeak := embeddingConst d b * (E.fwdSum+1) + M.obsCost b

lemma fwdPeak_nonneg : 0 ≤ E.fwdPeak :=
  add_nonneg (mul_nonneg (embeddingConst_nonneg _ _) (add_nonneg E.fwdSum_pos.le zero_le_one))
    (M.obsCost_nonneg _)

variable {E}

lemma Forward.renormalized (h : E.Forward L δ I a) (hy : y ∈ I) :
    HBound b 0 (M.R (-y) (a y)) ((E.fwdSum+1)*δ) := by
  have h1 := h.telescope h.zero hy (h.traj.sub hy) (show (0:ℝ) ∈ Icc 0 0 from ⟨le_rfl,le_rfl⟩)
    (show b ∈ Icc 0 b from ⟨E.bpos.le,le_rfl⟩)
  rw [zero_sub,sub_self,M.R_zero,mul_zero,exp_zero,mul_one] at h1
  have h2 := h1.mono (mul_le_of_le_one_right (mul_nonneg E.fwdSum_pos.le h.nonneg)
    (Real.rpow_le_one h.level h.small.1 (M.loss_pos E.bpos.le E.sub.2).le))
  have h3 := h2.add (((h.traj.mem h.zero).weaken E.sub.2.le le_rfl).mono h.init)
  rw [sub_add_cancel] at h3
  exact h3.mono (by linarith)

theorem Forward.improve (h : E.Forward L δ I a) (hy : y ∈ I) :
    M.Peaks (E.fwdPeak * δ) y (a y) := by
  have h1 := ((h.renormalized hy).sup E.sub.1).2
  rw [M.R_supNorm] at h1
  refine (peaks_linear E.regular E.sub E.rate (h.traj.sub hy) h.nonneg (h.high hy) h1).mono ?_
  unfold fwdPeak
  exact le_of_eq (by ring)

end CriticalEstimates
end FLRW.Model
