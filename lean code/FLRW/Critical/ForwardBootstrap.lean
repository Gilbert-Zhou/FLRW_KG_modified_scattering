import FLRW.Critical.Crossing
import FLRW.Critical.ForwardBound

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z : ℝ}
namespace CriticalEstimates

variable {E}

lemma small.mono (h : E.small L) (h0 : 0 ≤ D) (h1 : D ≤ L) : E.small D := by
  have hh := Real.rpow_le_rpow h0 h1 M.k_pos.le
  exact ⟨h1.trans h.1,(mul_le_mul_of_nonneg_left hh E.control.Ppos.le).trans h.2.1,
    (mul_le_mul_of_nonneg_left hh M.lipFactor_pos.le).trans h.2.2⟩

lemma forward_initial (E : M.CriticalEstimates s b η) (hu : HBound s 0 u δ) :
    M.Peaks (E.fwdPeak*δ) 0 u := by
  have hi := (((hu.1.weaken E.sub.2.le le_rfl).mono hu.2).sup E.sub.1).2
  refine (peaks_linear E.regular E.sub E.rate le_rfl hu.nonneg
    (by simpa only [mul_zero,exp_zero,mul_one] using hu) hi).mono ?_
  have hn := mul_nonneg (mul_nonneg (embeddingConst_nonneg d b) E.fwdSum_pos.le) hu.nonneg
  unfold fwdPeak
  linarith

lemma forward_bootstrap (h : E.small L) (hδ : E.fwdPeak*δ < L)
    (hy : 0 ≤ y) (ha : M.Trajectory s 0 (Icc 0 y) a) (hi : hNorm s 0 (a 0) ≤ δ) :
    E.Forward L δ (Icc 0 y) a := by
  have hz := left_mem_Icc.mpr hy
  have h0 := (E.forward_initial (show HBound s 0 (a 0) δ from ⟨ha.mem hz,hi⟩)).le.trans hδ.le
  have h1 : ∀ t ∈ Icc (0:ℝ) y, M.amplitudeSize t (a t) ≤ L := by
    apply bootstrap_forward ha.size_cont h0
    intro t ht hf
    have h2 := ha.mono (Icc_subset_Icc_right ht.2) ordConnected_Icc
    have hh : E.Forward L δ (Icc 0 t) a :=
      ⟨h,h2,left_mem_Icc.mpr ht.1,⟨fun _ hz' =>
        Peaks.of_le E.regular hz'.1 (h2.mem hz') (hf _ hz')⟩,hi⟩
    exact (hh.improve (right_mem_Icc.mpr ht.1)).le.trans_lt hδ
  exact ⟨h,ha,hz,⟨fun _ ht => Peaks.of_le E.regular ht.1 (ha.mem ht) (h1 _ ht)⟩,hi⟩

lemma Forward.sharpen (h : E.Forward L δ I a) (hk : E.fwdPeak*δ ≤ K) (hk' : K ≤ L) :
    E.Forward K δ I a :=
  ⟨h.small.mono ((mul_nonneg E.fwdPeak_nonneg h.nonneg).trans hk) hk',h.traj,h.zero,
    ⟨fun _ ht => (h.improve ht).mono hk⟩,h.init⟩

end CriticalEstimates
end FLRW.Model
