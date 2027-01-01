import FLRW.Average.Defect
import FLRW.Average.Perturbed
import FLRW.Average.Correction

noncomputable section
open Real Filter Set Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {s r L y P C : ℝ} {x : CField d}

def amplitudeSize (y : ℝ) (x : CField d) :=
  max (supNorm x) (supNorm (M.disp y x))

structure Peaks (L y : ℝ) (x : CField d) : Prop where
  amp : Bounded x
  amp_le : supNorm x ≤ L
  disp : Bounded (M.disp y x)
  disp_le : supNorm (M.disp y x) ≤ L

structure PeakOn (L : ℝ) (I : Set ℝ) (a : Amplitude d) : Prop where
  atTime : ∀ ⦃y : ℝ⦄, y ∈ I → M.Peaks L y (a y)

structure CriticalControl (s P C : ℝ) : Prop where
  regular : M.Regular s
  critical : M.p = M.pc
  Ppos : 0 < P
  Cpos : 0 < C
  high : ∀ {L y : ℝ}, 0 ≤ y → ∀ {x : CField d}, InH s 0 x → M.Peaks L y x →
    HBound s 0 (M.rhs y x) (P * L^M.k * hNorm s 0 x)
  defect : ∀ {L y : ℝ}, 0 ≤ y → ∀ {x : CField d}, InH s 0 x → M.Peaks L y x →
    ‖M.rhs y x - M.fastField (M.fastAngle y) x‖ ≤
      C * L^M.k * exp (-M.ρ s 0*y) * hNorm s 0 x

theorem critical_control (hs : M.Regular s) (hp : M.p = M.pc) :
    ∃ P C, M.CriticalControl s P C := by
  obtain ⟨P,hp',hP⟩ := M.rhs_bound hs 0
  obtain ⟨C,hc,hC⟩ := M.critical_defect hs hp
  refine ⟨P,C,hs,hp,hp',hc,?_,?_⟩
  · intro L t ht u hu h
    have hh := hP _ ht u hu L h.disp h.disp_le
    simpa only [fade,M.β_eq_one_iff.mpr hp,sub_self,zero_mul,exp_zero,one_mul] using hh
  · intro L t ht u hu h
    exact hC _ ht u hu _ h.amp h.amp_le h.disp h.disp_le

variable {M}

lemma Peaks.nonneg (h : M.Peaks L y x) : 0 ≤ L :=
  (supNorm_nonneg _).trans h.amp_le

lemma Peaks.le (h : M.Peaks L y x) : M.amplitudeSize y x ≤ L := max_le h.amp_le h.disp_le

lemma Peaks.mono (h : M.Peaks L y x) (hL : L ≤ P) : M.Peaks P y x :=
  ⟨h.amp,h.amp_le.trans hL,h.disp,h.disp_le.trans hL⟩

lemma PeakOn.mono {I J : Set ℝ} {a : Amplitude d} (h : M.PeakOn L I a) (hj : J ⊆ I) :
    M.PeakOn L J a := ⟨fun _ hy => h.atTime (hj hy)⟩

lemma Peaks.of_le (hs : M.Regular s) (hy : 0 ≤ y) (hx : InH s 0 x)
    (h : M.amplitudeSize y x ≤ L) : M.Peaks L y x :=
  ⟨(hx.bounded hs.1).1,(max_le_iff.mp h).1,
    (((M.disp_bound (hs.half M) hy hx).1.bounded hs.1).1.of_complexify).1,(max_le_iff.mp h).2⟩

lemma unit_pow (M : Model d) (hL : L ≤ 1) (hl : 0 ≤ L) : L ^ M.k ≤ 1 :=
  Real.rpow_le_one hl hL M.k_pos.le

end FLRW.Model
