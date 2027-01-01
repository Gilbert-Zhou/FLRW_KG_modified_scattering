import FLRW.Coarse.Persistence
import FLRW.Wave.Domains
import FLRW.Evolution.Dependence

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d} {q : M.ComparisonData P s b η U}
open CriticalEstimates
namespace WaveFamily
variable (H : M.WaveFamily P s b₁)

theorem high (hs : M.Regular s) (hp : M.BandParameters s b₁ H.b S γ ζ H.η)
    (hu : u ∈ H.front r) : M.Trajectory s r forwardTime (H.F u) := by
  obtain ⟨K,hK⟩ := hp.paralinear P H.U.poly_pos zero_le_one
  exact H.cmp.high_trajectory (H.direct_low hu.2) (H.cut_size hu.2) hK hp.eta
    (by rw [H.trace hu.2];exact hu.1) hs H.E.beta ⟨H.E.sub.1,H.E.sub.2.trans H.sub.2⟩

theorem depends (hs : M.Regular s) (hp : M.BandParameters s b₁ H.b S γ ζ H.η)
    {V : Set (CField d)} (hv : V ⊆ H.front r) :
    (FLRW.H d s r).Depends (FLRW.H d s r) H.F V := by
  have hu : V ⊆ (FLRW.H d s r).carrier := fun _ hx => (hv hx).1
  refine ⟨hu,fun _ hx => (H.high hs hp (hv hx)).path,?_⟩
  intro u hx T hT ε hε
  have ha (v) (hy : v ∈ V) := (H.high hs hp (hv hy)).mono
    (show Icc 0 T ⊆ forwardTime from Icc_subset_Ici_self) ordConnected_Icc
  have ht : HTendsto s r (fun v => H.F v 0) ((FLRW.H d s r).near V u) (H.F u 0) := by
    rw [H.trace (hv hx).2]
    exact (h_near hu hx).congr (Domain.near_mem.mono fun _ hy => (H.trace (hv hy).2).symm)
  have hm : ∀ᶠ v in (FLRW.H d s r).near V u, M.Trajectory s r (Icc 0 T) (H.F v) :=
    Domain.near_mem.mono ha
  exact Domain.near_delta (((ha u hx).dependence H.E.beta (left_mem_Icc.mpr hT) hm ht) ε hε)
    (fun _ _ => hNorm_nonneg _ _ _)

end WaveFamily
end FLRW.Model
