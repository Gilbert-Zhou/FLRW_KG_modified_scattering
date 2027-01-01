import FLRW.Critical.Uniform

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {v' : Amplitude d} {n m : ℕ} {J : Set ℝ}
variable {V : ℕ → Amplitude d}

variable {E}

namespace CutLimit
variable (h : E.CutLimit L δ W V a)
include h

theorem rhs_uniform (y : ℝ) : TendstoUniformlyOn (fun n t => M.rhs t (V n t))
    (fun t => M.rhs t (a t)) atTop (Icc 0 y) := by
  have ht := (E.tail_limit L δ E.bpos.le).const_mul (M.lipFactor*L^M.k)
  rw [mul_zero] at ht
  apply uniform_of_error ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)] with n hn
  intro t ht
  have hx : t ∈ Icc 0 (n:ℝ) := ⟨ht.1,ht.2.trans hn⟩
  have h1 := h.peak ht.1
  have h2 := (h.cuts.cut n).trunc.peak.atTime hx
  have h3 := M.rhs_lipschitz ht.1 ((h.mem ht.1).half (E.regular_b.half M))
    (((h.cuts.cut n).trunc.traj.mem hx).half (E.regular.half M)) h1.disp h1.disp_le
      h2.disp h2.disp_le
  have h4 := (h.close hx (show (0:ℝ) ∈ Icc 0 b from ⟨le_rfl,E.bpos.le⟩)).2
  rw [hNorm_basic] at h4
  rw [fade,M.β_eq_one_iff.mpr E.control.critical,sub_self,zero_mul,exp_zero,one_mul] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left h4
    (mul_nonneg M.lipFactor_pos.le (rpow_nonneg h1.nonneg _)))

theorem trajectory : M.Trajectory b 0 forwardTime a := by
  apply trajectory_of_restrictions
  intro y hy
  refine ⟨E.regular_b,fun _ ht => ht.1,ordConnected_Icc,h.path y,?_⟩
  intro t u ht hu
  have hi := ordConnected_Icc.uIcc_subset ht hu
  have hc := (h.traj_eventual y).mono fun _ hn => hn.rhs_cont.mono hi
  have hp := (h.rhs_uniform y).mono hi
  have hh := hp.tendsto_intervalIntegral_of_continuousOn (μ := MeasureTheory.volume) hc
  apply tendsto_nhds_unique hh
  apply ((h.limit u hu.1).sub (h.limit t ht.1)).congr'
  filter_upwards [h.traj_eventual y] with n hn
  exact (hn.eq ht hu).symm

end CutLimit

structure Incoming (E : M.CriticalEstimates s b η) (L δ : ℝ) (a : Amplitude d)
    (W : CField d) : Prop where
  data : E.EndData L δ W
  traj : M.Trajectory b 0 forwardTime a
  peak : M.PeakOn L forwardTime a
  error : ∀ x ≥ (0:ℝ), ∀ r ∈ Icc 0 b, HBound r 0 (a x-M.R x W) (E.tailSize L δ r x)
  approx : ∃ V : ℕ → Amplitude d, E.CutLimit L δ W V a

theorem Sizing.incoming (h : E.Sizing K ε) (hk : E.backPeak < K)
    (hδ : δ ≤ ε) (hu : HBound s 0 W δ) : ∃ a, E.Incoming (K*δ) δ a W := by
  choose V hV using h.cut hk hδ hu
  have hh : E.Cuts (K*δ) δ W V := ⟨hV⟩
  obtain ⟨a,ha⟩ := hh.pointwise
  have hi : E.CutLimit (K*δ) δ W V a := ⟨hh,ha⟩
  exact ⟨a,hh.data,hi.trajectory,⟨fun _ ht => hi.peak ht⟩,
    fun _ hx _ hr => hi.error hx hr,⟨V,hi⟩⟩

lemma Incoming.strong (h : E.Incoming L δ a W) : HC1 b 0 a := h.traj.C1

end CriticalEstimates
end FLRW.Model
