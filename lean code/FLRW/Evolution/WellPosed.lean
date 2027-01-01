import FLRW.Evolution.RecoverBound
import FLRW.Evolution.Dependence

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r : ℝ} {U : Set (Data d)}
  {D : Data d} {A : Data d → Amplitude d}

theorem initialAmp_near (M : Model d) (hs : 1/2 ≤ s)
    (hu : U ⊆ (DataSpace d s).carrier) (hd : D ∈ U) :
    HTendsto s 0 M.initialAmp ((DataSpace d s).near U D) (M.initialAmp D) := by
  have h := (Domain.near_dist (A := DataSpace d s) (U := U) (x := D)).const_mul
    (M.backwardBound 0 * (1+|M.h|))
  rw [mul_zero] at h
  refine ⟨M.initialAmp_mem hs (hu hd),Domain.near_mem.mono
    (fun _ he => M.initialAmp_mem hs (hu he)),squeeze_zero' (.of_forall fun _ =>
      hNorm_nonneg _ _ _) ?_ h⟩
  filter_upwards [Domain.near_mem] with E he
  exact M.initialAmp_dist hs (hu he) (hu hd)

theorem wellPosed_of_trajectories (hs : M.Regular s) (hβ : 1 ≤ M.β)
    (hu : U ⊆ (DataSpace d s).carrier) (ha : ∀ D ∈ U, M.Trajectory s 0 forwardTime (A D))
    (he : ∀ D ∈ U, A D 0 = M.initialAmp D) :
    M.WellPosed s U (fun D => M.recoverPath (A D)) := by
  have hg (D : Data d) (hd : D ∈ U) : M.GlobalFrom s D (M.recoverPath (A D)) := by
    have h := (ha D hd).recover.2
    rw [he _ hd,M.initialData_amp (hs.half M).le (hu hd)] at h
    exact h.global hs hβ
  refine ⟨⟨hu,fun _ hd => (hg _ hd).1.1.1,?_⟩,hg⟩
  intro D hd B hB ε hε
  let L := (DataSpace d s).near U D
  have hm : ∀ᶠ E in L, E ∈ U := Domain.near_mem
  have ha₀ := M.initialAmp_near (hs.half M).le hu hd
  have ht : HTendsto s 0 (fun E => A E 0) L (A D 0) := by
    rw [he D hd]
    refine ⟨ha₀.atLimit,?_,ha₀.tends.congr' ?_⟩
    · filter_upwards [hm] with E hE
      exact (ha E hE).mem (show (0:ℝ) ≤ 0 from le_rfl)
    · filter_upwards [hm] with E hE
      rw [he E hE]
  have hsub : Icc 0 (ell B) ⊆ forwardTime := Icc_subset_Ici_self
  have hc := ((ha _ hd).mono hsub ordConnected_Icc).dependence hβ
    (left_mem_Icc.mpr (ell_nonneg hB))
    (hm.mono fun E hE => (ha E hE).mono hsub ordConnected_Icc) ht
  have hp := mul_pos (show 0 < 1+|M.h| by positivity) (M.forwardBound_pos B)
  apply Domain.near_delta _ (fun _ _ => dataNorm_nonneg _ _)
  filter_upwards [hm,hc _ (div_pos hε hp)] with E hE h
  intro t ht'
  have ht'' := ell_mem ht'
  exact (M.recover_dist ht' (hs.half M).le ((ha _ hE).mem (hsub ht''))
    ((ha _ hd).mem (hsub ht''))).trans_lt ((lt_div_iff₀' hp).mp (h _ ht''))

end FLRW.Model
