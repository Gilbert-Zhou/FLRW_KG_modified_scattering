import FLRW.EdSScattering
import FLRW.Scattering
import FLRW.LongObstruction
import FLRW.TerminalHomeomorph
import FLRW.GrowthLimits
import FLRW.Linear.Variation
import FLRW.Bilinear.Estimate

/-! The five closed statements in manuscript order. The coefficient variation
formula and the directional estimate are exported for the comparisons in §§2.2 and 2.4. -/
namespace FLRW

theorem main : MainStatement :=
  ⟨edsScattering, scattering, longObstruction, terminalHomeomorph, growthLimits⟩

end FLRW
