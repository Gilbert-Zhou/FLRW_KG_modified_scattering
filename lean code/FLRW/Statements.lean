import FLRW.EdSDefinitions
import FLRW.Energy
import FLRW.TerminalDefinitions

/-!
Closed targets from §1 of FLRW_KG_main.tex. The only imported FLRW modules
are definitions and prerequisites for the operators used in them.
-/
namespace FLRW

/-- thm:eds, (1.3)--(1.4). -/
def EdSStatement : Prop :=
  ∀ m lam : ℝ, ∀ hm : 0 < m, ∀ hl : lam ≠ 0, (edsModel m lam hm hl).EdSConclusion

/-- thm:general and prop:pair. The conditional finite-energy uniqueness
claim (3.6) is independent of the regularity orders used in (1.6), (1.7)
and the small-data construction (3.5). -/
def ScatteringStatement : Prop :=
  ∀ d : ℕ, ∀ M : Model d,
    (M.p = M.pc → M.BackwardUnique) ∧
    ∀ s : ℝ, M.pc ≤ M.p → M.Regular s →
    M.SmallGlobal s ∧
    (M.pc < M.p → M.ShortRange s) ∧
    (M.p = M.pc → ∀ b η : ℝ, Model.Suborder d s b → M.Rate s b η →
      M.CriticalPhysical s b η ∧ M.PairedDirections s b η)

/-- thm:long. Both implications concern any given finite-energy trajectory.
Only the first has (4.2) as a hypothesis. -/
def LongObstructionStatement : Prop :=
  ∀ d : ℕ, ∀ M : Model d, M.p ≤ M.pc → ∀ v : Path d, M.EnergySolution v →
    (M.EnergyIdentity v → ∀ w : Path d, M.Linear (1/2) w →
      Model.StrongCompares v w → Set.EqOn v 0 forwardTime) ∧
    (M.p ≤ 2 → ∀ w : Path d, M.Linear (1/2) w →
      Model.Compares v w → Set.EqOn w 0 forwardTime)

/-- thm:log. Partitions and admissible lower orders must exist. -/
def TerminalStatement : Prop :=
  ∀ d : ℕ, ∀ M : Model d, ∀ s r : ℝ, M.p = M.pc → M.Regular s →
    Nonempty (SquarePartition d) ∧ (∃ b₁, M.Allowed s b₁) ∧
    ∀ P : SquarePartition d, ∀ b₁ : ℝ, M.Allowed s b₁ →
      M.TerminalGeometry s r b₁ P ∧ M.WaveMaps s r b₁ P

/-- thm:top-growth, (1.15)--(1.17). -/
def GrowthStatement : Prop :=
  ∀ d : ℕ, ∀ M : Model d, ∀ s r : ℝ, M.p = M.pc → M.Regular s →
    ∀ P : SquarePartition d, ∀ b₁ : ℝ, M.Allowed s b₁ → M.Growth s r b₁ P

def MainStatement : Prop :=
  EdSStatement ∧ ScatteringStatement ∧ LongObstructionStatement ∧
    TerminalStatement ∧ GrowthStatement

end FLRW
