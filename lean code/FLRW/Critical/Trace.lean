import FLRW.Critical.Pair
import FLRW.Analysis.Approx
import FLRW.Evolution.Dependence

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {U : Set (CField d)} {F B : CField d → Amplitude d} {S : CField d → CField d}

def input (d : ℕ) (s ε : ℝ) := (H d s 0).ClosedBallAt 0 ε

structure Direct (K ε : ℝ) (F : CField d → Amplitude d) (S : CField d → CField d) : Prop where
  size : E.Sizing K ε
  atInput : ∀ u ∈ input d s ε,
    E.Outgoing (K*hNorm s 0 u) (hNorm s 0 u) (F u) (S u) ∧ F u 0 = u

structure Reverse (K ε : ℝ) (B : CField d → Amplitude d) : Prop where
  size : E.Sizing K ε
  atInput : ∀ W ∈ input d s ε,
    E.Incoming (K*hNorm s 0 W) (hNorm s 0 W) (B W) W

lemma input_bound (h : u ∈ input d s ε) : HBound s 0 u ε := h_closed_iff.mp h
lemma input_subset : input d s ε ⊆ (H d s 0).carrier := fun _ h => h.1

variable {E}

theorem Sizing.direct (h : E.Sizing K ε) : ∃ F S, E.Direct K ε F S := by
  have hf (u : CField d) (hu : u ∈ input d s ε) :=
    h.outgoing (input_bound hu).2 (input_bound hu).1.bound
  choose! F S hS using hf
  exact ⟨F,S,h,hS⟩

theorem Sizing.reverse (h : E.Sizing K ε) (hk : E.backPeak < K) : ∃ B, E.Reverse K ε B := by
  have hf (u : CField d) (hu : u ∈ input d s ε) :=
    h.incoming hk (input_bound hu).2 (input_bound hu).1.bound
  choose! B hB using hf
  exact ⟨B,h,hB⟩

lemma trace_near {g : CField d → CField d} (hβ : 1 ≤ M.β) (_hU : U ⊆ (H d s 0).carrier)
    (hx : x ∈ Icc 0 t) (hy : y ∈ Icc 0 t) (hf : ∀ u ∈ U, M.Trajectory s 0 (Icc 0 t) (F u))
    (hi : ∀ u ∈ U, F u x = g u) (hu : u ∈ U)
    (hg : HTendsto s 0 g ((H d s 0).near U u) (g u)) :
    HTendsto s 0 (fun v => F v y) ((H d s 0).near U u) (F u y) := by
  have ha : ∀ᶠ v in (H d s 0).near U u, M.Trajectory s 0 (Icc 0 t) (F v) :=
    Domain.near_mem.mono hf
  have ht : HTendsto s 0 (fun v => F v x) ((H d s 0).near U u) (F u x) := by
    rw [hi u hu]
    exact hg.congr (Domain.near_mem.mono fun _ hv => (hi _ hv).symm)
  exact ((hf _ hu).dependence hβ hx ha ht).atPoint (hf _ hu) ha hy

theorem Direct.approx_map (h : E.Direct K ε F S) (ht : 0 ≤ t) :
    (H d s 0).Maps (H d b 0) (fun u => M.R (-t) (F u t)) (input d s ε) := by
  refine Domain.Maps.of_near input_subset (fun _ hu =>
    ((h.atInput _ hu).1.path.renormalized ht).1) (fun _ _ _ _ => hNorm_nonneg _ _ _) ?_
  intro u hu
  have hf (v : CField d) (hv : v ∈ input d s ε) :=
    (h.atInput _ hv).1.path.traj.mono (show Icc 0 t ⊆ forwardTime from fun _ hi => hi.1)
      ordConnected_Icc
  have hi := trace_near E.beta input_subset (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    hf (fun _ hv => (h.atInput _ hv).2) hu (h_near input_subset hu)
  exact ((M.R_limit E.regular (t := -t) tendsto_const_nhds hi).lower E.sub.2 0).tends

end CriticalEstimates
end FLRW.Model
