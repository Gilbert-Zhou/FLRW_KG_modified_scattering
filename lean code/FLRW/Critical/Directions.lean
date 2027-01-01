import FLRW.Critical.Composition

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {U : Set (CField d)} {F B : CField d → Amplitude d} {S : CField d → CField d}

include E

theorem paired : M.PairedDirections s b η := by
  have hp := E.control.critical
  obtain ⟨K,ε,F,S,B,h,g⟩ := E.families
  refine ⟨ε,h.size.pos,S,fun W => B W 0,build_maps h g,?_⟩
  intro c hc
  let η' := M.ρ b c / 20
  have hr : M.Rate b c η' := by
    unfold Rate η'
    constructor <;> linarith [M.ρ_pos E.bpos hc.2]
  obtain ⟨E'⟩ := critical_estimates E.regular_b hp hc hr
  obtain ⟨K',ε',F',S',B',h',g'⟩ := E'.families
  obtain ⟨L,hL,hU⟩ := backward_radius hp hc hr
  obtain ⟨δ,hd,hε,h0,h1,h2⟩ := common_radius h.size h'.size hL
  refine ⟨η',ε',δ,hr,h'.size.pos,hd,hε,S',fun W => B' W 0,build_maps h' g',?_⟩
  intro u hu
  have hδ := h_closed_iff.mp hu
  have hi : u ∈ input d s ε := h_closed_iff.mpr (hδ.mono hε)
  have h3 := mul_le_mul_of_nonneg_left hδ.2 E.end_pos.le
  have h4 := (h.output hi).mono h3
  have hu' : S u ∈ input d b ε' := h_closed_iff.mpr (h4.mono h0)
  have hv' : B u 0 ∈ input d b ε' := h_closed_iff.mpr ((g.output hi).mono (h3.trans h0))
  refine ⟨hu',hv',compose_reverse h g' hi hu' hU ?_ ?_,compose_direct g h' hi hv'⟩
  · exact (mul_le_mul_of_nonneg_left hδ.2 (E.pair_pos h.size.one).le).trans h1
  · exact (mul_le_mul_of_nonneg_left h4.2 (E'.pair_pos h'.size.one).le).trans h2

end CriticalEstimates
end FLRW.Model
