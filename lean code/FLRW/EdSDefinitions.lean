import FLRW.ScatteringDefinitions

noncomputable section
open Filter Topology Set MeasureTheory

namespace FLRW

def edsKappa (m lam : ℝ) : ℝ := 4 * lam / (3 * Real.pi * m)

namespace Model

variable (M : Model 3)

/-- The first norm in (1.3) is *after* phase compensation. -/
def EdSErrors (C δ : ℝ) (u : Path 3) (W : CField 3) : Prop :=
  HBound 2 0 W (C*δ) ∧
  ∀ t ≥ (0 : ℝ),
    let Zt := M.Z t (M.v u t)
    (∃ E : CField 3,
      (∀ᵐ x ∂volume, E x = Zt x *
        Complex.exp (↑(edsKappa M.m M.lam * ‖W x‖ * ell t) * Complex.I) - W x) ∧
      ‖E‖ ≤ C*δ * T t ^ (-(1:ℝ)/4)) ∧
    HBound (13/8) 0 (Zt - M.R (ell t) W) (C*δ * T t ^ (-(1:ℝ)/16))

/-- A single choice of argument works at every time. No continuity of the
argument across zeros is imposed. -/
def EdSCosine (C δ : ℝ) (u : Path 3) (W : CField 3) : Prop :=
  ∃ w : Space 3 → ℂ, Rep W w ∧ ∃ θ : Space 3 → ℝ,
    (∀ x, w x = ↑‖w x‖ * Complex.exp (↑(θ x) * Complex.I)) ∧
    (∀ x, w x = 0 → θ x = 0) ∧
    ∀ t ≥ (0 : ℝ), ∃ U : Space 3 → ℝ, Rep (u t).1 U ∧
      ∀ x, |U x - (T t)⁻¹ * ‖w x‖ *
        Real.cos (M.m*t - edsKappa M.m M.lam * ‖w x‖ * ell t + θ x)| ≤
          C * δ * T t ^ (-1 - (1:ℝ)/16)

/-- All gradients here are weak derivatives. -/
def EdSGradient (u : Path 3) (W : CField 3) : Prop :=
  ∃ R : CField 3, (∀ᵐ x ∂volume, R x = (↑‖W x‖ : ℂ)) ∧
  ∃ G : Fin 3 → CField 3, WeakGradient R G ∧
  ∃ F : RField 3, (∀ᵐ x ∂volume, F x = ‖W x‖ * gradLength G x) ∧
  ∃ HZ : ℝ → Fin 3 → CField 3,
    (∀ t ≥ (0 : ℝ), WeakGradient (M.Z t (M.v u t)) (HZ t)) ∧
    0 < |edsKappa M.m M.lam| * ‖F‖ ∧
    Tendsto (fun t => gradNorm (HZ t) / ell t) atTop (𝓝 (|edsKappa M.m M.lam| * ‖F‖))

def EdSConclusion : Prop :=
  M.h = 1 ∧ M.β = 1 ∧ M.q = 0 ∧ M.κ = edsKappa M.m M.lam ∧
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∃ F : Data 3 → Path 3,
    let U := (DataSpace 3 (9/4)).ClosedBallAt 0 δ₀
    M.WellPosed (9/4) U F ∧
    ∀ D ∈ U, ∃ W : CField 3,
      M.EdSErrors C (dataNorm (9/4) D) (F D) W ∧
      M.EdSCosine C (dataNorm (9/4) D) (F D) W ∧
      M.Zprofile (F D) W ∧
      (∀ Y : CField 3, InH 2 0 Y → M.Zprofile (F D) Y → Y = W) ∧
      (D ≠ 0 → ¬ M.Ordinary (F D) ∧ M.PeakLimit (F D) W ∧ M.EdSGradient (F D) W)

end Model
end FLRW
