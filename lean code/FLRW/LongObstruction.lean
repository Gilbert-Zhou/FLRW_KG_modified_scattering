import FLRW.Statements
import FLRW.LongRange.Separation
import FLRW.LongRange.Rigidity

/-! Theorem 1.5. The second branch makes no use of the energy identity. -/
namespace FLRW

theorem longObstruction : LongObstructionStatement := by
  intro d M hp v hv
  constructor
  · intro he w hw hc
    have h : M.LongComparison v w := Or.inl hc
    exact hv.zero_of_strong_zero hp he hc (h.wave_zero hp hv hw)
  · intro h₂ w hw hc
    have h : M.LongComparison v w := Or.inr ⟨h₂,hc⟩
    exact h.wave_zero hp hv hw

end FLRW
