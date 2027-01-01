import FLRW.Spaces

/-!
The distributional equation and the graph of the *exact* linear evolution.
The graph is defined by a linear KG trajectory with its L² limit at infinity,
not by an unspecified propagator or by the free mass oscillator.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
namespace FLRW

variable {d : ℕ}

abbrev ST (d : ℕ) := ℝ × Space d
def future (d : ℕ) : Set (ST d) := {z | 0 < z.1}
def Test (ψ : ST d → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ future d
def dtTest (ψ : ST d → ℝ) (z : ST d) : ℝ :=
  deriv (fun t => ψ (t,z.2)) z.1
def lapTest (ψ : ST d → ℝ) (z : ST d) : ℝ :=
  laplacian (fun x => ψ (z.1,x)) z.2

/-- A jointly measurable representative on positive time. Traces are always
taken from the continuous L²-valued curve, never from this representative. -/
def SectionRep (u : ℝ → RField d) (U : ST d → ℝ) : Prop :=
  AEStronglyMeasurable U (volume.restrict (future d)) ∧
  LocallyIntegrableOn U (future d) volume ∧
  ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), (fun x => U (t,x)) =ᵐ[volume] u t

def IntegralZero (F : ST d → ℝ) : Prop :=
  IntegrableOn F (future d) volume ∧ (∫ z in future d, F z) = 0

/-- The second argument is the velocity. The sign of the spatial term
comes from two integrations by parts in x. -/
def WeakSystem (cSq drag pot : ℝ → ℝ) (force : ℝ → ℝ → ℝ)
    (u : Path d) : Prop :=
  ∃ U G : ST d → ℝ, SectionRep (fun t => (u t).1) U ∧ SectionRep (fun t => (u t).2) G ∧
    LocallyIntegrableOn (fun z => force z.1 (U z)) (future d) volume ∧
    ∀ ψ : ST d → ℝ, Test ψ →
      IntegralZero (fun z => U z * dtTest ψ z + G z * ψ z) ∧
      IntegralZero (fun z => -G z * dtTest ψ z - cSq z.1 * U z * lapTest ψ z +
        (drag z.1 * G z + pot z.1 * U z - force z.1 (U z)) * ψ z)

namespace Model

variable (M : Model d)

def speedSq (t : ℝ) : ℝ := T t ^ (-2 * M.α)
def damping (t : ℝ) : ℝ := (d : ℝ) * M.α / T t
def potential (t : ℝ) : ℝ := M.m ^ 2 + M.q / T t ^ 2

/-- The physical equation (1.1), with arbitrary coupling g for the linear case. -/
def Physical (g : ℝ) (u : Path d) : Prop :=
  WeakSystem M.speedSq M.damping (fun _ => M.m^2) (fun _ x => g * M.N x) u

/-- The conjugated equation (2.1). -/
def Reduced (g : ℝ) (v : Path d) : Prop :=
  WeakSystem M.speedSq (fun _ => 0) M.potential (fun t x => g * T t ^ (-M.β) * M.N x) v

def Solves (s : ℝ) (u : Path d) : Prop :=
  (DataSpace d s).OnPath u ∧ M.Physical M.lam u

def SolvesFrom (s : ℝ) (D : Data d) (u : Path d) : Prop :=
  M.Solves s u ∧ u 0 = D

def GlobalFrom (s : ℝ) (D : Data d) (u : Path d) : Prop :=
  M.SolvesFrom s D u ∧ CauchyClass s u ∧
  ∀ u' : Path d, M.SolvesFrom s D u' → EqOn u' u forwardTime

def Linear (s : ℝ) (w : Path d) : Prop :=
  (DataSpace d s).OnPath w ∧ M.Reduced 0 w

def PhysicalLinear (s : ℝ) (u : Path d) : Prop :=
  (DataSpace d s).OnPath u ∧ M.Physical 0 u

/-- Characteristic relation for (2.4). Exact KG comparison through the
specified point at time t, with terminal amplitude A. -/
def LinearAt (t : ℝ) (A : CField d) (D : Data d) : Prop :=
  ∃ w : Path d, M.Linear (1/2) w ∧ w t = D ∧
    Tendsto (fun τ => M.Z τ (w τ)) atTop (𝓝 A)

/-- v, w denote the rescaled pairs. -/
def Compares (v w : Path d) : Prop :=
  Tendsto (fun t => ‖(v t).1 - (w t).1‖ + ‖(v t).2 - (w t).2‖) atTop (𝓝 0)

def StrongCompares (v w : Path d) : Prop :=
  Tendsto (fun t => dataNorm (1/2) (v t - w t)) atTop (𝓝 0)

def Ordinary (u : Path d) : Prop :=
  ∃ l : Path d, M.PhysicalLinear (1/2) l ∧ Compares (M.v u) (M.v l)

def AmplitudeOf (u : Path d) (a : Amplitude d) : Prop :=
  ∀ y ≥ (0 : ℝ), M.LinearAt (time y) (a y) (M.v u (time y))

/-- The Duhamel equation (2.6). The force and its amplitude are identified
by actual a.e. and linear KG relations at each time. The integral is
required both in L² and in weighted Fourier coordinates. -/
def AmplitudeEquation (s : ℝ) (u : Path d) (a : Amplitude d) : Prop :=
  (H d s 0).OnPath a ∧ M.AmplitudeOf u a ∧
  ∃ F : ℝ → RField d, ∃ A : Amplitude d, ∃ J : Amplitude d,
    (∀ y ≥ (0 : ℝ),
      ((F y : Space d → ℝ) =ᵐ[volume] fun x => M.N ((M.v u (time y)).1 x)) ∧
      InH (s-1/2) 0 (complexify (F y)) ∧ M.LinearAt (time y) (A y) (0,F y) ∧
      ((J y : Space d → ℂ) =ᵐ[volume] weighted s 0 (A y))) ∧
    ∀ y ≥ (0 : ℝ),
      let c := fun z : ℝ => M.lam * Real.exp ((1-M.β)*z)
      IntervalIntegrable (fun z => c z • A z) volume 0 y ∧
      IntervalIntegrable (fun z => c z • J z) volume 0 y ∧
      a y = a 0 + ∫ z in (0:ℝ)..y, c z • A z ∧
      (((∫ z in (0:ℝ)..y, c z • J z) : CField d) : Space d → ℂ) =ᵐ[volume]
        weighted s 0 (a y - a 0)

/-- One trajectory, in both variables. -/
def Orbit (s : ℝ) (u : Path d) (a : Amplitude d) : Prop :=
  M.Solves s u ∧ CauchyClass s u ∧ M.Reduced M.lam (M.v u) ∧ M.AmplitudeEquation s u a

end Model
end FLRW
