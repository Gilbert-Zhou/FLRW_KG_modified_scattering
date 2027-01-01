import FLRW.Branch.Exact
import FLRW.Coarse.Dependence
import FLRW.Wave.Maps
import FLRW.Graph.Inclusions

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d} {q : M.ComparisonData P s b η U}
open CriticalEstimates
namespace WaveFamily
variable (H : M.WaveFamily P s b₁)

lemma profile_ne (hu : HBound b₁ 0 u H.cut) (hn : u ≠ 0) : H.S u ≠ 0 := by
  intro hz
  have he := H.left hu (by rw [hz];exact H.zero_mem)
  rw [hz,H.inverse_zero] at he
  exact hn he.symm

theorem growth (hs : M.Regular s) (ha : M.Allowed s b₁)
    (hp : M.BandParameters s b₁ H.b S γ ζ H.η) (r : ℝ) : M.Growth s r b₁ P := by
  obtain ⟨N⟩ := norm_data P r H.sub.2
  refine ⟨H.cut/N.low, div_pos H.cut_pos N.low_pos, H.F,
    H.depends hs hp (H.front_ball N),?_⟩
  intro u hu
  have hf := H.front_ball N hu
  have hw := (H.front_maps r).2.1 hf
  have h₁ := H.cut_input hf.2
  have ho := (H.direct.atInput _ h₁).1.path.traj.recover.1
  have he : M.AmplitudeOf (M.recoverPath (H.F u)) (H.F u) := ho.2.2.2.2.1
  have hl := H.direct_low hf.2
  have hc := H.cut_size hf.2
  have hi : InH s r (H.F u 0) := by rw [H.trace hf.2]; exact hf.1
  refine ⟨M.recoverPath (H.F u),H.S u,hw,ho,H.trace hf.2,
    (H.direct.pair h₁).profile H.E.sub H.E.rate,H.cmp.top_convergence hl hc hp hi he,?_⟩
  intro hn
  exact hl.exact_growth he (H.cmp.tight hl hc hp hs (H.high hs hp hf) (h_of_terminal ha hw))
    (H.profile_ne hf.2 hn)

end WaveFamily
end FLRW.Model
