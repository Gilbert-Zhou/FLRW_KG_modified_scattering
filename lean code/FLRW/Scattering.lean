import FLRW.Statements
import FLRW.ShortRange
import FLRW.SmallGlobal
import FLRW.Critical.Directions
import FLRW.Critical.Physical

/-! Theorem 1.3 of the main manuscript. -/
namespace FLRW

theorem Model.critical_scattering {d : ℕ} {M : Model d} {s b η : ℝ}
    (hs : M.Regular s) (hp : M.p = M.pc) (hb : Model.Suborder d s b) (hr : M.Rate s b η) :
    M.CriticalPhysical s b η ∧ M.PairedDirections s b η := by
  obtain ⟨E⟩ := Model.critical_estimates hs hp hb hr
  obtain ⟨K,ε,F,S,B,h,_⟩ := E.families
  exact ⟨h.physical,E.paired⟩

theorem scattering : ScatteringStatement := by
  intro d M
  refine ⟨M.backwardUnique,?_⟩
  intro s hp hs
  refine ⟨?_,fun h => Model.shortRange hs h,fun h _ _ hb hr =>
    Model.critical_scattering hs h hb hr⟩
  rcases hp.eq_or_lt with h | h
  · obtain ⟨b,hb,hb'⟩ := exists_between hs.1
    have hbs : Model.Suborder d s b := ⟨hb,hb'⟩
    obtain ⟨η,hr⟩ := M.exists_rate hs hbs
    exact (Model.critical_scattering hs h.symm hbs hr).1.smallGlobal
  · exact (Model.shortRange hs h).smallGlobal

end FLRW
