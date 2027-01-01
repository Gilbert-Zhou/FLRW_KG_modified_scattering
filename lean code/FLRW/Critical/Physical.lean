import FLRW.Critical.Maps
import FLRW.Short.Data

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates
variable {U : Set (CField d)} {F B : CField d → Amplitude d} {S : CField d → CField d}

variable {E}

lemma Direct.restored (h : E.Direct K ε F S) (hu : u ∈ input d s ε)
    (h1 : hNorm s 0 u ≤ 1) :
    M.PhysicalBounds s b η (M.freeCost*1+E.pairCost K) (hNorm s 0 u)
      (M.recoverPath (F u)) (S u) := by
  have ht := (h.atInput u hu).1.path
  exact (h.pair hu).physical E.sub E.rate (E.pair_pos h.size.one).le zero_le_one
    ⟨hNorm_nonneg _ _ _,h1⟩ ht.traj.recover.1.2.2.2.2.1 (by rw [one_mul]; exact ht.top)

lemma Direct.wellPosed (h : E.Direct K ε F S) {U : Set (Data d)} (hu : U ⊆ (DataSpace d s).carrier)
    (ht : MapsTo M.initialAmp U (input d s ε)) :
    M.WellPosed s U (fun D => M.recoverPath (F (M.initialAmp D))) :=
  wellPosed_of_trajectories (A := F ∘ M.initialAmp) E.regular E.beta hu
    (fun _ hd => (h.atInput _ (ht hd)).1.path.traj) (fun _ hd => (h.atInput _ (ht hd)).2)

theorem Direct.physical (h : E.Direct K ε F S) : M.CriticalPhysical s b η := by
  obtain ⟨δ,hδ,hn⟩ := critical_nonzero E.control.critical E.sub E.rate (E.pairCost K)
  let R := min ε (min δ 1) / M.traceConst
  let U := (DataSpace d s).ClosedBallAt 0 R
  have ht := M.traceConst_pos
  have hR : 0 < R := div_pos (lt_min h.size.pos (lt_min hδ zero_lt_one)) ht
  have hs := (E.regular.half M).le
  have hu : U ⊆ (DataSpace d s).carrier := fun _ hd => hd.1
  have ha (D : Data d) (hd : D ∈ U) :
      HBound s 0 (M.initialAmp D) (min ε (min δ 1)) := by
    have hj : dataNorm s (D-0) ≤ R := hd.2
    rw [sub_zero] at hj
    exact (M.initialAmp_bound hs (hu hd)).mono ((le_div_iff₀' ht).mp hj)
  have hi : MapsTo M.initialAmp U (input d s ε) := fun D hd =>
    h_closed_iff.mpr ((ha D hd).mono (min_le_left _ _))
  have hf := h.wellPosed hu hi
  have hm := h.maps.comp ((M.initialHomeo hs).1.mono hu) hi
  have hc : 0 < M.freeCost*1+E.pairCost K :=
    add_pos_of_nonneg_of_pos (mul_nonneg M.freeCost_nonneg zero_le_one) (E.pair_pos h.size.one)
  refine ⟨R,(M.freeCost*1+E.pairCost K)*M.traceConst,hR,mul_pos hc ht,_,_,hf,hm,?_⟩
  intro D hd
  have hD := (ha D hd).2.trans (min_le_right _ _)
  have hb := h.restored (hi hd) (hD.trans (min_le_right _ _))
  have hP := hb.enlarge (D := (M.freeCost*1+E.pairCost K)*M.traceConst) (ε := dataNorm s D)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (M.initialAmp_bound hs (hu hd)).2 hc.le)
  have hZ := hP.zprofile E.sub E.rate
  refine ⟨hP,hZ,fun _ _ hW => hW.unique hZ,?_⟩
  intro hne
  have hO := (h.atInput _ (hi hd)).1.path.traj.recover.1
  apply hn _ ⟨hNorm_nonneg _ _ _,hD.trans (min_le_left _ _)⟩ _ _ _ hO (h.pair (hi hd)) _ _ hP
  exact fun he => hne (((hf.2 D hd).1.2).symm.trans he)

end CriticalEstimates
end FLRW.Model
