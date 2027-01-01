import FLRW.Equation

noncomputable section
open MeasureTheory Set Filter Topology

namespace FLRW.Model
variable {d : ℕ} (M : Model d)

def potentialIntegral (f : RField d) : ℝ := ∫ x, |f x| ^ (M.p + 1)
def E₀ (t : ℝ) (D : Data d) (g : ℝ) : ℝ :=
  (‖D.2‖^2 + M.speedSq t * g^2 + M.m^2 * ‖D.1‖^2) / 2
def energy (t : ℝ) (D : Data d) (g : ℝ) : ℝ :=
  M.E₀ t D g + M.q / (2 * T t^2) * ‖D.1‖^2 -
    M.lam / ((M.p + 1) * T t ^ M.β) * M.potentialIntegral D.1

def energyRate (t : ℝ) (D : Data d) (g : ℝ) : ℝ :=
  -M.α / T t ^ (1 + 2*M.α) * g^2 - M.q / T t^3 * ‖D.1‖^2 +
    M.lam * M.β / ((M.p + 1) * T t ^ (1 + M.β)) * M.potentialIntegral D.1

/-- Exactly the extra premise (4.2) of the first implication of Theorem 1.5. -/
def EnergyIdentity (v : Path d) : Prop :=
  ∃ G : ℝ → Fin d → CField d,
    (∀ t ≥ (0:ℝ), WeakGradient (complexify (v t).1) (G t) ∧
      Integrable (fun x => |(v t).1 x| ^ (M.p + 1)) volume) ∧
    let E := fun t => M.energy t (v t) (gradNorm (G t))
    (∀ R ≥ (0 : ℝ), AbsolutelyContinuousOnInterval E 0 R) ∧
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt E (M.energyRate t (v t) (gradNorm (G t))) t

def EnergySolution (v : Path d) : Prop :=
  (DataSpace d (1/2)).OnPath v ∧ M.Reduced M.lam v

end FLRW.Model
