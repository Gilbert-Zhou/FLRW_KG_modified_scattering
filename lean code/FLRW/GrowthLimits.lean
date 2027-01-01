import FLRW.Statements
import FLRW.Wave.Growth

/-! Theorem 1.9 with the actual wave family from Theorem 1.7. -/
namespace FLRW

theorem growthLimits : GrowthStatement := by
  intro d M s r hp hs P b₁ ha
  obtain ⟨H,S,γ,ζ,h⟩ := Model.wave_parameters hp hs ha P
  exact H.growth hs ha h r

end FLRW
