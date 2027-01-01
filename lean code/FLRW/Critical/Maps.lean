import FLRW.Critical.Continuity
import FLRW.Flow.PhysicalBounds
import FLRW.Evolution.WellPosed

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {U : Set (CField d)} {F B : CField d → Amplitude d} {S : CField d → CField d}

variable {E}

lemma Direct.pair (h : E.Direct K ε F S) (hu : u ∈ input d s ε) :
    M.PairBounds s b η (E.pairCost K) (hNorm s 0 u) (M.recoverPath (F u)) (F u) (S u) := by
  have hh := (h.atInput _ hu).1
  exact hh.ends.pair h.size.one (hNorm_nonneg _ _ _) hh.path.traj.recover.1.2.2.2.2.1

lemma Reverse.pair (h : E.Reverse K ε B) (hu : u ∈ input d s ε) :
    M.PairBounds s b η (E.pairCost K) (hNorm s 0 u) (M.recoverPath (B u)) (B u) u := by
  have hh := h.atInput _ hu
  exact hh.ends.pair h.size.one (hNorm_nonneg _ _ _) hh.traj.recover.1.2.2.2.2.1

theorem build_maps (h : E.Direct K ε F S) (g : E.Reverse K ε B) :
    M.CriticalMaps s b η ε S (fun W => B W 0) := by
  have hi := ((M.initialHomeo (E.regular_b.half M).le).2.1).comp g.maps g.maps.2.1
  refine ⟨E.pairCost K,E.pair_pos h.size.one,fun W => M.initialData (B W 0),
    h.maps,g.maps,hi,?_,?_⟩
  · intro u hu
    have hf := h.atInput u hu
    have hp := h.pair hu
    have hA := hp.profile E.sub E.rate
    exact ⟨_,_,hf.1.path.traj.recover.1,hf.2,hp,hA,fun _ hY => hY.unique hA⟩
  · intro W hW
    have hB := g.atInput W hW
    have hp := g.pair hW
    have hh := hB.traj.recover
    exact ⟨_,_,hh.1,hB.strong,rfl,hh.2.2,hp,hp.profile E.sub E.rate⟩

theorem families (E : M.CriticalEstimates s b η) :
    ∃ K ε F S B, E.Direct K ε F S ∧ E.Reverse K ε B := by
  obtain ⟨K,ε,h,hK⟩ := E.sizing E.backPeak
  obtain ⟨F,S,hS⟩ := h.direct
  obtain ⟨B,hB⟩ := h.reverse hK
  exact ⟨K,ε,F,S,B,hS,hB⟩

lemma Direct.output (h : E.Direct K ε F S) (hu : u ∈ input d s ε) :
    HBound b 0 (S u) (E.endCost * hNorm s 0 u) := (h.atInput _ hu).1.ends.final

lemma Reverse.output (h : E.Reverse K ε B) (hu : u ∈ input d s ε) :
    HBound b 0 (B u 0) (E.endCost * hNorm s 0 u) := (h.atInput _ hu).ends.init

end CriticalEstimates
end FLRW.Model
