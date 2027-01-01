import FLRW.Bands

noncomputable section
open Filter Topology Set MeasureTheory

namespace FLRW.Model

variable {d : ℕ} (M : Model d)

/-- The metric, global inclusions and nonlinear regularity in (1.10)--(1.12).
There is no smallness quantifier in these clauses. -/
def TerminalGeometry (s r b₁ : ℝ) (P : SquarePartition d) : Prop :=
  let A := M.Terminal P s r b₁
  (∀ W ∈ A.carrier, ∀ U ∈ A.carrier, BandFinite s r (M.B P W - M.B P U)) ∧
  A.IsCompleteMetric ∧
  (∀ Q : SquarePartition d, ∀ c : ℝ, M.Allowed s c →
    A.SameTopology (M.Terminal Q s r c)) ∧
  (H d s (r+1)).Embeds A ∧ A.Embeds (H d s (r-1)) ∧
  (∀ W ∈ A.carrier, M.PowerIn s r W) ∧
  A.carrier ∩ (H d s r).carrier = {W | InH s r W ∧ M.PowerIn s (r+1) W}

/-- All local maps use this same PDE relation at the indicated common
lower order. The terminal *space* itself contains no such relation. -/
def Corresponds (c γ L : ℝ) (X W : CField d) : Prop :=
  ∃ u : Path d, ∃ a : Amplitude d, M.Orbit c u a ∧ a 0 = X ∧
    M.Aprofile a W ∧ M.BackwardClass γ L W u a

/-- For the small pairs constructed here we exhibit one common rate τ.
This choice puts them in the uniqueness class; it does not restrict the
exponent in BackwardUnique. -/
def WaveMaps (s r b₁ : ℝ) (P : SquarePartition d) : Prop :=
  let A := M.Terminal P s r b₁
  let Hs := H d s r
  let Hm := H d s (r-1)
  ∃ c L K : ℝ, let τ := M.ρ c 0 / 2
   Suborder d b₁ c ∧ 0 < τ ∧ 0 < L ∧
   0 < K ∧ M.LipConstant K ∧ K * L ^ M.k < τ ∧
  ∃ U V : Set (CField d), ∃ S W : CField d → CField d,
    Hs.Neighborhood 0 U ∧ A.Neighborhood 0 V ∧ Hs.HomeoOn A S W U V ∧
    S 0 = 0 ∧ W 0 = 0 ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X ∈ U, M.Corresponds c τ L X (S X) ∧
      A.dist (S X) 0 ≤ C * hNorm s r X ∧ hNorm s r X ≤ C * A.dist (S X) 0) ∧
    (∀ Y ∈ V, M.Corresponds c τ L (W Y) Y) ∧
    ∃ ε : ℝ, 0 < ε ∧
      let D := Hs.ClosedBallAt 0 ε
      Hs.Maps Hm S D ∧ Hs.Maps Hm W D ∧
      ∀ X ∈ D, M.Corresponds c τ L X (S X) ∧ M.Corresponds c τ L (W X) X

/-- Full vector Γ, with zero value prescribed on the zero set. -/
def Gamma (W : CField d) (G : Fin d → CField d) (x : Space d) : Space d :=
  if W x = 0 then 0 else
    WithLp.toLp 2 (fun i => M.κ * (M.p - 1) * ‖W x‖ ^ (M.p - 3) *
      (star (W x) * G i x).re)

def momentFunction (W : CField d) (G : Fin d → CField d) (μ : ℝ) (x : Space d) : ℝ :=
  ‖W x‖ * ‖M.Gamma W G x‖ ^ μ

def moment (W : CField d) (G : Fin d → CField d) (μ : ℝ) : ℝ :=
  (eLpNorm (M.momentFunction W G μ) 2 volume).toReal

def growthFactor (μ r' y : ℝ) : ℝ := y ^ μ * (1 + Real.log y) ^ r'

def Orders (top r μ r' : ℝ) : Prop :=
  (0 < μ ∧ μ < top) ∨ (0 < μ ∧ μ = top ∧ r' ≤ r)

/-- The norm of the complete weighted sequence in (1.15), plus the three
strong errors. All four finiteness conditions are explicit. -/
def TopConvergence (s r : ℝ) (P : SquarePartition d) (u : Path d)
    (a : Amplitude d) (W : CField d) : Prop :=
  let E := fun y => M.movingB P a y - M.B P W
  let F := fun y => M.R (-y) (a y) - W
  let G := fun y => a y - M.R y W
  let V := fun y => complexify ((M.v u (time y)).1 - M.C₀ (time y) (M.R y W))
  (∀ y ≥ (0:ℝ), BandFinite s r (E y) ∧
    InH s (r-1) (F y) ∧ InH s (r-1) (G y) ∧ InH s (r-1) (V y)) ∧
  Tendsto (fun y => bandNorm s r (E y) + hNorm s (r-1) (F y) +
    hNorm s (r-1) (G y) + hNorm s (r-1) (V y)) atTop (𝓝 0)

/-- The same gradient and moment are used in each of the four limits. -/
def ExactGrowth (s r : ℝ) (u : Path d) (a : Amplitude d) (W : CField d) : Prop :=
  ∃ G : Fin d → CField d, WeakGradient W G ∧
    (∀ μ : ℝ, 0 < μ → μ ≤ s →
      MemLp (M.momentFunction W G μ) 2 volume ∧ 0 < M.moment W G μ) ∧
    (∀ μ r' : ℝ, Orders s r μ r' →
      let C := M.moment W G μ
      let D := growthFactor μ r'
      let V := fun y => M.v u (time y)
      (∀ y ≥ (1:ℝ), InH μ r' (a y) ∧ M.InAction μ r' (time y) (V y) ∧
        InH μ r' (complexify (V y).1)) ∧
      Tendsto (fun y => hNorm μ r' (a y) / D y) atTop (𝓝 C) ∧
      Tendsto (fun y => M.action μ r' (time y) (V y) / D y) atTop (𝓝 C) ∧
      Tendsto (fun y => hNorm μ r' (complexify (V y).1) / D y) atTop
        (𝓝 (C / Real.sqrt 2))) ∧
    ∀ μ r' : ℝ, Orders (s-1/2) r μ r' →
      let g := fun y => complexify (M.v u (time y)).2
      (∀ y ≥ (1:ℝ), InH μ r' (g y)) ∧
      Tendsto (fun y => hNorm μ r' (g y) / growthFactor μ r' y) atTop
        (𝓝 (M.m * M.moment W G μ / Real.sqrt 2))

def Growth (s r b₁ : ℝ) (P : SquarePartition d) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ A : CField d → Amplitude d,
    let U := (H d s r).ClosedBallAt 0 ε
    (H d s r).Depends (H d s r) A U ∧
    ∀ X ∈ U, ∃ u : Path d, ∃ W ∈ (M.Terminal P s r b₁).carrier,
      M.Orbit b₁ u (A X) ∧ A X 0 = X ∧ M.Aprofile (A X) W ∧
      M.TopConvergence s r P u (A X) W ∧ (X ≠ 0 → M.ExactGrowth s r u (A X) W)

end FLRW.Model
