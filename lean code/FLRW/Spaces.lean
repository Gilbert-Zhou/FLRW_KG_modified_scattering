import FLRW.Parameters
import FLRW.Topology
import PDE.Analysis.Fourier.UnitaryNormalization
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
The ambient spaces are *classes* over Lebesgue measure. The orders occurring
in the statements are positive, or ordinary L² at order zero. Weighted norms
are used only with membership proofs, also in estimates and limiting statements.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff
namespace FLRW

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev RField (d : ℕ) := Lp ℝ 2 (volume : Measure (Space d))
abbrev CField (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))
abbrev Data (d : ℕ) := RField d × RField d
abbrev Path (d : ℕ) := ℝ → Data d
abbrev Amplitude (d : ℕ) := ℝ → CField d
abbrev forwardTime := Ici (0 : ℝ)

variable {d : ℕ}

def complexify : RField d →L[ℝ] CField d := Complex.ofRealCLM.compLpL 2 volume
def realPart : CField d →L[ℝ] RField d := Complex.reCLM.compLpL 2 volume
def imagPart : CField d →L[ℝ] RField d := Complex.imCLM.compLpL 2 volume

/-- (2π)^(-d/2) with kernel exp(-i x·ξ), including on all of L². -/
def FT : CField d ≃ₗᵢ[ℂ] CField d := PDE.Analysis.Fourier.unitaryFourierEquiv

def bracket (ξ : Space d) : ℝ := Real.sqrt (1 + ‖ξ‖^2)
def weight (s r : ℝ) (ξ : Space d) : ℝ :=
  bracket ξ ^ s * (1 + Real.log (bracket ξ)) ^ r
def weighted (s r : ℝ) (f : CField d) (ξ : Space d) : ℂ :=
  weight s r ξ • (FT f) ξ

def InH (s r : ℝ) (f : CField d) : Prop := MemLp (weighted s r f) 2 volume
def hNorm (s r : ℝ) (f : CField d) : ℝ := (eLpNorm (weighted s r f) 2 volume).toReal
def H (d : ℕ) (s r : ℝ) : Domain (CField d) where
  carrier := {f | InH s r f}
  dist f g := hNorm s r (f - g)

def HBound (s r : ℝ) (f : CField d) (B : ℝ) : Prop :=
  InH s r f ∧ hNorm s r f ≤ B

def InData (s : ℝ) (u : Data d) : Prop :=
  InH (s+1/2) 0 (complexify u.1) ∧ InH (s-1/2) 0 (complexify u.2)
def dataNorm (s : ℝ) (u : Data d) : ℝ :=
  hNorm (s+1/2) 0 (complexify u.1) + hNorm (s-1/2) 0 (complexify u.2)
def DataSpace (d : ℕ) (s : ℝ) : Domain (Data d) where
  carrier := {u | InData s u}
  dist u v := dataNorm s (u - v)

def Bounded {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume : Measure (Space d))) : Prop := MemLp f ∞ volume
def supNorm {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume : Measure (Space d))) : ℝ := (eLpNorm f ∞ volume).toReal
def Rep {E : Type*} [NormedAddCommGroup E]
    (f : Lp E 2 (volume : Measure (Space d))) (g : Space d → E) : Prop :=
  Continuous g ∧ (g =ᵐ[volume] f)

def HDeriv (s r : ℝ) (f : Amplitude d) (g : CField d) (t : ℝ) : Prop :=
  InH s r g ∧
  Tendsto (fun z : ℝ => |z - t|⁻¹ * hNorm s r (f z - f t - (z-t) • g))
    (𝓝[forwardTime] t) (𝓝 0)

def HC1 (s r : ℝ) (f : Amplitude d) : Prop :=
  (H d s r).OnPath f ∧ ∃ g : Amplitude d, (H d s r).OnPath g ∧
    ∀ t ≥ (0 : ℝ), HDeriv s r f (g t) t

def CauchyClass (s : ℝ) (u : Path d) : Prop :=
  (DataSpace d s).OnPath u ∧
  ∀ t ≥ (0 : ℝ), HDeriv (s-1/2) 0 (fun τ => complexify (u τ).1) (complexify (u t).2) t

def axis (i : Fin d) : Space d := EuclideanSpace.single i 1
def partialR (i : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  fderiv ℝ f x (axis i)
def laplacian (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i : Fin d, partialR i (partialR i f) x

/-- Componentwise distributional gradients, with no pointwise derivative on the zero set. -/
def WeakGradient (u : CField d) (G : Fin d → CField d) : Prop :=
  ∀ i : Fin d, ∀ ψ : Space d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    let F := fun x : Space d => partialR i ψ x • u x + ψ x • G i x
    Integrable F volume ∧ (∫ x, F x) = 0

def gradLength (G : Fin d → CField d) (x : Space d) : ℝ :=
  Real.sqrt (∑ i : Fin d, ‖G i x‖^2)

def gradNorm (G : Fin d → CField d) : ℝ := Real.sqrt (∑ i : Fin d, ‖G i‖^2)

namespace Model

variable (M : Model d)

def omega (t : ℝ) (ξ : Space d) : ℝ :=
  Real.sqrt (M.m ^ 2 + T t ^ (-2 * M.α) * ‖ξ‖ ^ 2)

def actionDensity (s r t : ℝ) (u : Data d) (ξ : Space d) : ℝ :=
  weight s r ξ ^ 2 * (M.omega t ξ / M.m * ‖FT (complexify u.1) ξ‖ ^ 2 +
    ‖FT (complexify u.2) ξ‖ ^ 2 / (M.m * M.omega t ξ))
def InAction (s r t : ℝ) (u : Data d) : Prop :=
  Integrable (M.actionDensity s r t u) volume
def action (s r t : ℝ) (u : Data d) : ℝ :=
  Real.sqrt (∫ ξ, M.actionDensity s r t u ξ)

def conjugateData (u : Data d) : Data d := (u.1, u.2 + M.h • u.1)

def rescale (t : ℝ) (u : Data d) : Data d :=
  (T t ^ M.h • u.1, T t ^ M.h • (u.2 + (M.h / T t) • u.1))

def v (u : Path d) : Path d := fun t => M.rescale t (u t)

def carrierWave (t : ℝ) : ℂ := Complex.exp (↑(M.m * t) * Complex.I)
def C₀ (t : ℝ) (a : CField d) : RField d := realPart (M.carrierWave t • a)
def D₀ (t : ℝ) (a : CField d) : RField d := -M.m • imagPart (M.carrierWave t • a)
def Z (t : ℝ) (u : Data d) : CField d :=
  (M.carrierWave t)⁻¹ • (complexify u.1 - (Complex.I / M.m) • complexify u.2)

end Model
end FLRW
