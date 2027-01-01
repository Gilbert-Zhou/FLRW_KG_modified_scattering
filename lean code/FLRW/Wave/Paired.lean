import FLRW.Wave.Family
import FLRW.TerminalDefinitions

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d} {q : M.ComparisonData P s b η U}
open CriticalEstimates
namespace WaveFamily
variable (H : M.WaveFamily P s b₁)

lemma trace (hu : HBound b₁ 0 u H.cut) : H.F u 0 = u :=
  (H.direct.atInput _ (H.cut_input hu)).2

lemma direct_low (hu : HBound b₁ 0 u H.cut) :
    M.LowBounds H.b H.U (hNorm b₁ 0 u) (H.F u) (H.S u) :=
  (H.low _ (H.cut_input hu)).1

lemma reverse_low (hw : HBound b₁ 0 W H.cut) :
    M.LowBounds H.b H.U (hNorm b₁ 0 W) (H.G W) W :=
  (H.low _ (H.cut_input hw)).2

lemma front_class (hu : HBound b₁ 0 u H.cut) :
    M.BackwardClass (M.ρ H.b 0/2) H.L (H.S u) (M.recoverPath (H.F u)) (H.F u) :=
  (H.direct.pair (H.cut_input hu)).backwardClass H.E.sub H.E.slower
    (H.E.regular_b.half M).le (H.direct_low hu).traj.recover.1 (H.cut_L hu)

lemma back_class (hw : HBound b₁ 0 W H.cut) :
    M.BackwardClass (M.ρ H.b 0/2) H.L W (M.recoverPath (H.G W)) (H.G W) :=
  (H.reverse.pair (H.cut_input hw)).backwardClass H.E.sub H.E.slower
    (H.E.regular_b.half M).le (H.reverse_low hw).traj.recover.1 (H.cut_L hw)

theorem direct_corresponds (hu : HBound b₁ 0 u H.cut) :
    M.Corresponds H.b (M.ρ H.b 0/2) H.L u (H.S u) :=
  ⟨_,_,(H.direct_low hu).traj.recover.1,H.trace hu,
    (H.direct.pair (H.cut_input hu)).profile H.E.sub H.E.rate,H.front_class hu⟩

theorem reverse_corresponds (hw : HBound b₁ 0 W H.cut) :
    M.Corresponds H.b (M.ρ H.b 0/2) H.L (H.inverse W) W :=
  ⟨_,_,(H.reverse_low hw).traj.recover.1,rfl,
    (H.reverse.pair (H.cut_input hw)).profile H.E.sub H.E.rate,H.back_class hw⟩

theorem left (hu : HBound b₁ 0 u H.cut) (hw : HBound b₁ 0 (H.S u) H.cut) :
    H.inverse (H.S u) = u :=
  ((H.unique _ _ _ _ _ (H.back_class hw) (H.front_class hu)).1
    (show (0:ℝ) ≤ 0 from le_rfl)).trans (H.trace hu)

theorem right (hw : HBound b₁ 0 W H.cut) (hu : HBound b₁ 0 (H.inverse W) H.cut) :
    H.S (H.inverse W) = W := by
  have he := (H.direct_low hu).traj.unique (H.reverse_low hw).traj H.E.beta
    (show (0:ℝ) ≤ 0 from le_rfl) (H.trace hu)
  have hh := (H.direct.pair (H.cut_input hu)).profile H.E.sub H.E.rate
  apply hh.unique
  apply ((H.reverse.pair (H.cut_input hw)).profile H.E.sub H.E.rate).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  rw [he hy]

lemma zero_mem : HBound b₁ 0 (0 : CField d) H.cut :=
  ⟨inH_zero _ _,(hNorm_zero _ _).trans_le H.cut_pos.le⟩

theorem direct_zero : H.S 0 = 0 := by
  have h := H.direct.output (H.cut_input H.zero_mem)
  rw [hNorm_zero,mul_zero] at h
  exact (hNorm_eq_zero h.1).mp (le_antisymm h.2 (hNorm_nonneg _ _ _))

theorem inverse_zero : H.inverse 0 = 0 := by
  have h := H.reverse.output (H.cut_input H.zero_mem)
  rw [hNorm_zero,mul_zero] at h
  exact (hNorm_eq_zero h.1).mp (le_antisymm h.2 (hNorm_nonneg _ _ _))

end WaveFamily
end FLRW.Model
