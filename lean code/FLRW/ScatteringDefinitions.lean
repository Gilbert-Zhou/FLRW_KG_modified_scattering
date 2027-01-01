import FLRW.Equation
import Manuscript.FLRW_KG_Core

/-!
Relations between the actual solutions and their profiles. The supplied
Core module is the source of rotate and of its well-definedness on L².
-/
noncomputable section
open Filter Topology Set MeasureTheory

namespace FLRW.Model

variable {d : ℕ} (M : Model d)

def R (y : ℝ) (W : CField d) : CField d := rotate M.κ M.k M.k_pos y W

def Zprofile (u : Path d) (W : CField d) : Prop :=
  Tendsto (fun t => M.Z t (M.v u t) - M.R (ell t) W) atTop (𝓝 0)

def Aprofile (a : Amplitude d) (W : CField d) : Prop :=
  Tendsto (fun y => a y - M.R y W) atTop (𝓝 0)

def WellPosed (s : ℝ) (U : Set (Data d)) (F : Data d → Path d) : Prop :=
  (DataSpace d s).Depends (DataSpace d s) F U ∧
  ∀ D ∈ U, M.GlobalFrom s D (F D)

def SmallGlobal (s : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ F : Data d → Path d,
    M.WellPosed s ((DataSpace d s).ClosedBallAt 0 ε) F

def ShortRange (s : ℝ) : Prop :=
  ∃ U V : Set (Data d), ∃ S W : Data d → Data d, ∃ F : Data d → Path d,
  ∃ C : ℝ, 0 < C ∧
    (DataSpace d s).Neighborhood 0 U ∧ (DataSpace d s).Neighborhood 0 V ∧
    (DataSpace d s).HomeoOn (DataSpace d s) S W U V ∧
    M.WellPosed s U F ∧ ∀ D ∈ U, ∃ l : Path d,
      M.PhysicalLinear s l ∧ M.PhysicalLinear (1/2) l ∧ l 0 = S D ∧
      Compares (M.v (F D)) (M.v l) ∧
      (∀ l' : Path d, M.PhysicalLinear (1/2) l' →
        Compares (M.v (F D)) (M.v l') → EqOn l' l forwardTime) ∧
      ∀ t ≥ (0:ℝ),
        let e := M.v (F D) t - M.v l t
        M.InAction s 0 t e ∧
        M.action s 0 t e ≤ C * dataNorm s D ^ M.p * T t ^ (1-M.β)

def PeakLimit (u : Path d) (W : CField d) : Prop :=
  (∀ t ≥ (0 : ℝ), Bounded (u t).1) ∧ Bounded W ∧ 0 < supNorm W ∧
    Tendsto (fun t => T t ^ M.h * supNorm (u t).1) atTop (𝓝 (supNorm W))

/-- Uniform in t and r, including r = 0 and both admissible endpoints. -/
def PhysicalBounds (s b η C δ : ℝ) (u : Path d) (W : CField d) : Prop :=
  InH b 0 W ∧ ∀ t ≥ (0 : ℝ), Bounded (M.v u t).1 ∧
    hNorm b 0 W + supNorm (M.v u t).1 ≤ C*δ ∧
    ∀ r ∈ Icc 0 b,
      let E := C * δ * T t ^ (-M.ρ s r + 3*η)
      HBound r 0 (complexify ((M.v u t).1 - M.C₀ t (M.R (ell t) W))) E ∧
      (r ≤ s-1/2 → HBound r 0 (M.Z t (M.v u t) - M.R (ell t) W) E)

def CriticalPhysical (s b η : ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∃ F : Data d → Path d, ∃ S : Data d → CField d,
    let U := (DataSpace d s).ClosedBallAt 0 ε
    M.WellPosed s U F ∧ (DataSpace d s).Maps (H d b 0) S U ∧
    ∀ D ∈ U, M.PhysicalBounds s b η C (dataNorm s D) (F D) (S D) ∧
      M.Zprofile (F D) (S D) ∧
      (∀ W : CField d, InH b 0 W → M.Zprofile (F D) W → W = S D) ∧
      (D ≠ 0 → ¬ M.Ordinary (F D) ∧ M.PeakLimit (F D) (S D))

/-- (3.5). δ is supplied by the designated endpoint, not by the other one. -/
def PairBounds (s b η C δ : ℝ) (u : Path d) (a : Amplitude d) (W : CField d) : Prop :=
  InH b 0 (a 0) ∧ InH b 0 W ∧ ∀ y ≥ (0 : ℝ),
    Bounded (a y) ∧ Bounded (M.v u (time y)).1 ∧
    hNorm b 0 (a 0) + hNorm b 0 W + supNorm (a y) + supNorm (M.v u (time y)).1 ≤ C*δ ∧
    ∀ r ∈ Icc 0 b, HBound r 0 (a y - M.R y W)
      (C * δ ^ (1 + M.k * (1-r/s)) * Real.exp (-(M.ρ s r - 3*η)*y))

/-- Competitors for (3.6) are arbitrary finite-energy physical solutions.
The trace is the exact linear inverse. Neither a higher Sobolev order nor
an energy identity is required. -/
def BackwardClass (γ L : ℝ) (W : CField d) (u : Path d) (a : Amplitude d) : Prop :=
  M.Solves (1/2) u ∧ M.AmplitudeOf u a ∧
  (∀ t ≥ (0 : ℝ), Bounded (M.v u t).1 ∧ supNorm (M.v u t).1 ≤ L) ∧
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℝ in atTop, ‖a y - M.R y W‖ ≤ K * Real.exp (-γ*y)

/-- The L² Lipschitz constant after bounding both physical suprema by L.
Here the difference forcing is acted on by the *actual* inverse evolution. -/
def LipConstant (C : ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ a b G : CField d, ∀ U V : Data d, ∀ F : RField d,
    M.LinearAt t a U → M.LinearAt t b V →
    Bounded U.1 → supNorm U.1 ≤ L → Bounded V.1 → supNorm V.1 ≤ L →
    (∀ᵐ x ∂volume, F x = M.N (U.1 x) - M.N (V.1 x)) → M.LinearAt t G (0,F) →
    ‖M.lam • G‖ ≤ C * L ^ M.k * ‖a-b‖

/-- The strict gap is the only condition on the decay exponent.
The same constant works for all bounds, rates and common profiles. -/
def BackwardUnique : Prop :=
  ∃ C : ℝ, 0 < C ∧ M.LipConstant C ∧
    ∀ γ L : ℝ, 0 ≤ L → C * L ^ M.k < γ →
    ∀ W : CField d, ∀ u v : Path d, ∀ a b : Amplitude d,
    M.BackwardClass γ L W u a → M.BackwardClass γ L W v b →
      EqOn a b forwardTime ∧ EqOn u v forwardTime

/-- Both maps act on initial amplitudes or terminal profiles.
The physical data of the inverse trajectories are also controlled. -/
def CriticalMaps (s b η ε : ℝ) (S W : CField d → CField d) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : CField d → Data d,
    let U := (H d s 0).ClosedBallAt 0 ε
    (H d s 0).Maps (H d b 0) S U ∧ (H d s 0).Maps (H d b 0) W U ∧
    (H d s 0).Maps (DataSpace d b) D U ∧
    (∀ A ∈ U, ∃ u : Path d, ∃ a : Amplitude d,
      M.Orbit s u a ∧ a 0 = A ∧ M.PairBounds s b η C (hNorm s 0 A) u a (S A) ∧
      M.Aprofile a (S A) ∧ (∀ Y, M.Aprofile a Y → Y = S A)) ∧
    (∀ Y ∈ U, ∃ u : Path d, ∃ a : Amplitude d,
      M.Orbit b u a ∧ HC1 b 0 a ∧ a 0 = W Y ∧ u 0 = D Y ∧
      M.PairBounds s b η C (hNorm s 0 Y) u a Y ∧ M.Aprofile a Y)

def PairedDirections (s b η : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ S W : CField d → CField d,
    M.CriticalMaps s b η ε S W ∧
    ∀ b₀ : ℝ, Suborder d b b₀ →
    ∃ η' ε' δ : ℝ, M.Rate b b₀ η' ∧ 0 < ε' ∧ 0 < δ ∧ δ ≤ ε ∧
      ∃ S' W' : CField d → CField d, M.CriticalMaps b b₀ η' ε' S' W' ∧
      ∀ X ∈ (H d s 0).ClosedBallAt 0 δ,
        S X ∈ (H d b 0).ClosedBallAt 0 ε' ∧ W X ∈ (H d b 0).ClosedBallAt 0 ε' ∧
        W' (S X) = X ∧ S' (W X) = X

end FLRW.Model
