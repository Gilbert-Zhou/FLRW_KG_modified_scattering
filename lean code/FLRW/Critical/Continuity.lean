import FLRW.Critical.Trace

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {U : Set (CField d)} {F B : CField d → Amplitude d} {S : CField d → CField d}

variable {E}

lemma Sizing.uniform_factor (h : E.Sizing K ε) (hδ : δ ∈ Icc 0 ε) (hc : 0 ≤ C) :
    C*δ*(K*δ)^(M.k*(1-b/s)) ≤ C*ε :=
  (mul_le_of_le_one_right (mul_nonneg hc hδ.1) (Real.rpow_le_one
    (mul_nonneg h.Kpos.le hδ.1) (h.atSize hδ).1 (M.loss_pos E.bpos.le E.sub.2).le)).trans
      (mul_le_mul_of_nonneg_left hδ.2 hc)

theorem Direct.maps (h : E.Direct K ε F S) :
    (H d s 0).Maps (H d b 0) S (input d s ε) := by
  have hp := E.rate.margin_pos.trans_le (E.rate.margin_le_two E.spos le_rfl)
  apply hMaps_of_approx input_subset (exp_tail_nat hp (E.fwdSum*ε))
  intro n
  have hn : 0 ≤ (n:ℝ) := by positivity
  refine ⟨_,h.approx_map hn,?_⟩
  intro u hu
  have hd := input_bound hu
  have h1 := ((h.atInput u hu).1.removed hn).neg
  rw [neg_sub] at h1
  exact h1.mono (mul_le_mul_of_nonneg_right (h.size.uniform_factor
    ⟨hNorm_nonneg _ _ _,hd.2⟩ E.fwdSum_pos.le) (exp_pos _).le)

lemma Reverse.approx_map (h : E.Reverse K ε B) (ht : 0 ≤ t)
    (hf : ∀ u ∈ input d s ε, E.Cut (K*hNorm s 0 u) (hNorm s 0 u) u t (F u)) :
    (H d s 0).Maps (H d b 0) (fun u => F u 0) (input d s ε) := by
  have ha (u : CField d) (hu : u ∈ input d s ε) := (hf u hu).trunc.traj
  have hi (u : CField d) (hu : u ∈ input d s ε) := (hf u hu).trunc.terminal
  have hβ := E.beta
  have _ := h.size
  refine Domain.Maps.of_near input_subset (fun _ hu =>
    ((ha _ hu).mem (left_mem_Icc.mpr ht)).mono E.sub.2.le le_rfl)
      (fun _ _ _ _ => hNorm_nonneg _ _ _) ?_
  intro u hu
  have hg := M.R_limit E.regular (t := t) tendsto_const_nhds (h_near input_subset hu)
  have hv := trace_near (g := M.R t) hβ input_subset (right_mem_Icc.mpr ht)
    (left_mem_Icc.mpr ht) ha hi hu hg
  exact (hv.lower E.sub.2 0).tends

theorem Reverse.maps (h : E.Reverse K ε B) :
    (H d s 0).Maps (H d b 0) (fun u => B u 0) (input d s ε) := by
  have hp := E.rate.margin_pos.trans_le (E.rate.margin_le E.spos le_rfl)
  apply hMaps_of_approx input_subset (exp_tail_nat hp (E.backSum*ε))
  intro n
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hv (u : CField d) (hu : u ∈ input d s ε) := (h.atInput u hu).approx
  choose! V hV using hv
  refine ⟨_,h.approx_map (F := fun u => V u n) hn (fun _ hu => (hV _ hu).cuts.cut n),?_⟩
  intro u hu
  have h1 := (hV u hu).close (n := n) (left_mem_Icc.mpr hn)
    (show b ∈ Icc 0 b from ⟨E.bpos.le,le_rfl⟩)
  exact h1.mono (mul_le_mul_of_nonneg_right (h.size.uniform_factor
    ⟨hNorm_nonneg _ _ _,(input_bound hu).2⟩ E.backSum_pos.le) (exp_pos _).le)

end CriticalEstimates
end FLRW.Model
