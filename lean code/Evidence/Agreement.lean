import FLRW.Main

/-!
Semantic audit of shared solutions, endpoint maps and profiles across orders.
All inputs are the constructed families and their existing domains.  In
particular the incoming comparison uses the same finite terminal times.
-/
noncomputable section
open Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r t q b c η ζ ε ε' K K' : ℝ}
  {I : Set ℝ} {a a' : Amplitude d} {X Y W : CField d} {u v : Path d}

/-- Agreement of two trajectories even when their Sobolev orders and
logarithmic weights differ. Choose a common strictly lower admissible order. -/
theorem Trajectory.agreeOn (ha : M.Trajectory s r I a) (hb : M.Trajectory t q I a')
    (hβ : 1 ≤ M.β) {x : ℝ} (hx : x ∈ I) (h0 : a x = a' x) : EqOn a a' I := by
  obtain ⟨l,hl,hl'⟩ := exists_between (lt_min ha.regular.1 hb.regular.1)
  have h₁ : Suborder d s l := ⟨hl,hl'.trans_le (min_le_left _ _)⟩
  have h₂ : Suborder d t l := ⟨hl,hl'.trans_le (min_le_right _ _)⟩
  exact (ha.lower h₁ 0).unique (hb.lower h₂ 0) hβ hx h0

/-- Equal initial data in any two admissible solution classes give both
the same physical trajectory and the same amplitude. -/
theorem Orbit.agreeOn (ha : M.Orbit s u a) (hb : M.Orbit t v a')
    (hs : M.Regular s) (ht : M.Regular t) (hβ : 1 ≤ M.β) (h0 : u 0 = v 0) :
    EqOn u v forwardTime ∧ EqOn a a' forwardTime := by
  have he := ha.2.2.2.2.1
  have he' := hb.2.2.2.2.1
  have hA : a 0 = a' 0 := by rw [he.trace.1,he'.trace.1,h0]
  have h := (ha.1.trajectory hs he).agreeOn (hb.1.trajectory ht he') hβ
    (show (0:ℝ) ≤ 0 from le_rfl) hA
  exact ⟨he.unique_path he' h,h⟩

/-- The finite-energy competitor class includes every constructed solution
with the prescribed bound and tail, also at the energy endpoint itself. -/
theorem backwardClass_of_data {γ L : ℝ} (hs : 1/2 ≤ s) (hu : M.Solves s u)
    (he : M.AmplitudeOf u a)
    (hL : ∀ t ≥ (0:ℝ), Bounded (M.v u t).1 ∧ supNorm (M.v u t).1 ≤ L)
    (hγ : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      ‖a y - M.R y W‖ ≤ C * Real.exp (-γ*y)) :
    M.BackwardClass γ L W u a :=
  ⟨hu.energy hs,he,hL,hγ⟩

namespace CriticalEstimates
variable {E : M.CriticalEstimates s b η} {E' : M.CriticalEstimates t c ζ}
  {F F' B B' : CField d → Amplitude d} {S S' : CField d → CField d}

theorem Direct.agreeOn (h : E.Direct K ε F S) (g : E'.Direct K' ε' F' S')
    (hu : X ∈ input d s ε) (hv : X ∈ input d t ε') :
    EqOn (F X) (F' X) forwardTime ∧ S X = S' X ∧
    EqOn (M.recoverPath (F X)) (M.recoverPath (F' X)) forwardTime := by
  have h₁ := h.atInput _ hu
  have h₂ := g.atInput _ hv
  have he := h₁.1.path.traj.agreeOn h₂.1.path.traj E.beta
    (show (0:ℝ) ≤ 0 from le_rfl) (h₁.2.trans h₂.2.symm)
  have ha := h₁.1.path.traj.recover.1.2.2.2.2.1
  have hb := h₂.1.path.traj.recover.1.2.2.2.2.1
  refine ⟨he,?_,ha.unique_path hb he⟩
  apply ((h.pair hu).profile E.sub E.rate).unique
  apply ((g.pair hv).profile E'.sub E'.rate).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  rw [he hy]

/-- In the backward construction both finite problems have *identical*
terminal amplitudes. Their limits agree without any loss of radius, or
comparison of the two families' constants and convergence rates. -/
theorem Reverse.agreeOn (h : E.Reverse K ε B) (g : E'.Reverse K' ε' B')
    (hu : W ∈ input d s ε) (hv : W ∈ input d t ε') :
    EqOn (B W) (B' W) forwardTime ∧ B W 0 = B' W 0 ∧
    EqOn (M.recoverPath (B W)) (M.recoverPath (B' W)) forwardTime := by
  have h₁ := h.atInput _ hu
  have h₂ := g.atInput _ hv
  obtain ⟨V,hV⟩ := h₁.approx
  obtain ⟨V',hV'⟩ := h₂.approx
  have he : EqOn (B W) (B' W) forwardTime := by
    intro y hy
    apply tendsto_nhds_unique (hV.limit y hy)
    apply (hV'.limit y hy).congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)] with n hn
    have hv₁ := (hV.cuts.cut n).trunc
    have hv₂ := (hV'.cuts.cut n).trunc
    exact hv₂.traj.agreeOn hv₁.traj E.beta hv₂.last
      (hv₂.terminal.trans hv₁.terminal.symm) (show y ∈ Icc 0 (n:ℝ) from ⟨hy,hn⟩)
  exact ⟨he,he (show (0:ℝ) ≤ 0 from le_rfl),
    h₁.traj.recover.1.2.2.2.2.1.unique_path h₂.traj.recover.1.2.2.2.2.1 he⟩

end CriticalEstimates

namespace WaveFamily
variable {P Q : SquarePartition d} (H : M.WaveFamily P s b) (J : M.WaveFamily Q t c)

/-- Both maps and trajectories on the common domain, including different
partitions and choices of the lower order. -/
theorem shared_maps (hx : HBound b 0 X H.cut) (hy : HBound c 0 X J.cut) :
    H.S X = J.S X ∧ H.inverse X = J.inverse X ∧
    EqOn (H.F X) (J.F X) forwardTime ∧ EqOn (H.G X) (J.G X) forwardTime := by
  have hd := H.direct.agreeOn J.direct (H.cut_input hx) (J.cut_input hy)
  have hr := H.reverse.agreeOn J.reverse (H.cut_input hx) (J.cut_input hy)
  exact ⟨hd.2.1,hr.2.1,hd.1,hr.1⟩

/-- Any witness for the orbit/profile clauses of Growth on the domain of
the scattering map in WaveMaps agrees with the map and its trajectory. -/
theorem shared_growth (hx : HBound b 0 X H.cut) (ht : M.Regular t)
    (h : M.Orbit t u a) (hX : a 0 = X) (hW : M.Aprofile a W) :
    W = H.S X ∧ EqOn a (H.F X) forwardTime ∧ EqOn u (M.recoverPath (H.F X)) forwardTime := by
  have hl := (H.direct_low hx).traj
  have he := h.2.2.2.2.1
  have ha := (h.1.trajectory ht he).agreeOn hl H.E.beta (show (0:ℝ) ≤ 0 from le_rfl)
    (hX.trans (H.trace hx).symm)
  refine ⟨hW.unique ?_,ha,he.unique_path hl.recover.1.2.2.2.2.1 ha⟩
  apply ((H.direct.pair (H.cut_input hx)).profile H.E.sub H.E.rate).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  rw [ha hy]

end WaveFamily
end FLRW.Model

#print axioms FLRW.Model.Orbit.agreeOn
#print axioms FLRW.Model.backwardClass_of_data
#print axioms FLRW.Model.CriticalEstimates.Direct.agreeOn
#print axioms FLRW.Model.CriticalEstimates.Reverse.agreeOn
#print axioms FLRW.Model.WaveFamily.shared_maps
#print axioms FLRW.Model.WaveFamily.shared_growth
