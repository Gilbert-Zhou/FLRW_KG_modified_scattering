import FLRW.Branch.Position
import FLRW.Branch.Velocity

noncomputable section
open Real MeasureTheory Filter Set Topology
open scoped ENNReal
namespace FLRW
variable {d : ℕ} {u v W : CField d} {G H : Fin d → CField d}
  {w : Space d → ℂ} {x z : Space d} {a b y t : ℝ}

namespace Model
variable {s r b η δ μ r' : ℝ} {M : Model d} {U : LowConstants} {g : Amplitude d}
variable {C D K L : ℝ} {V : Space d → Space d}
open scoped FourierTransform ContDiff
variable {φ : Space d → ℂ} {A B : Amplitude d}
variable {R ε : ℝ} {ξ : Space d}
variable {p : Path d} {c : ℝ → ℂ}

/-- The same spatial weak gradient and the same terminal state give all four
limits. The velocity is evaluated on the physical path in the amplitude graph. -/
theorem LowBounds.exact_growth (h : M.LowBounds b U δ g W) (he : M.AmplitudeOf p g)
    (ht : ∀ {μ r'}, Orders s r μ r' → TightDensity μ r' g) (hn : W ≠ 0) :
    M.ExactGrowth s r p g W := by
  have hi := h.poly.terminal.1
  obtain ⟨G,hg⟩ := inH_one_iff.mp (hi.mono (h.traj.regular.one_lt M).le le_rfl)
  have hw := hi.rep h.traj.regular.1
  refine ⟨G,hg,h.all_moments hg hw hn ht,?_,?_⟩
  · intro μ r' ho
    have hh := ht ho
    refine ⟨?_,h.momentLimit hg hw hh ho.positive,h.action_limit hg hw hh ho.positive he,
      h.position_limit hg hw hh ho.positive he⟩
    intro y hy
    have h₀ := zero_le_one.trans hy
    have h₁ := time_nonneg h₀
    have hm := hh.1 y hy
    have hs := he.at_time h₀
    exact ⟨hm,hs.inAction h₁ hm,(hs.position h₁ hm).1⟩
  intro μ r' ho
  exact h.speed_limit hg hw he ht ho

end Model
end FLRW
