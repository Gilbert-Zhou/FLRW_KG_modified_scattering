import FLRW.Statements
import FLRW.Partition.Exists
import FLRW.Graph.Modulus
import FLRW.Wave.Homeo

/-! Theorem 1.7. The terminal set and distance are defined independently of
the two solution operators. -/
namespace FLRW

theorem terminalHomeomorph : TerminalStatement := by
  intro d M s r hp hs
  refine ⟨squarePartition_exists d,M.exists_allowed hs,?_⟩
  intro P b₁ ha
  obtain ⟨H⟩ := Model.wave_family hp hs ha P
  exact ⟨Model.terminal_geometry ha P r,H.waves ha r⟩

end FLRW
