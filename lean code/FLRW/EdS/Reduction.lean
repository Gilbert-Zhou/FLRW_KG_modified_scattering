import FLRW.EdS.Cosine
import FLRW.EdS.Limit
import FLRW.Statements

/-! End of the EdS argument. This reduction is independent of any choice
of forward solution or representative outside the stated data ball. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW

theorem Model.PeakLimit.ne_zero {d : ℕ} {M : Model d} {u : Path d} {W : CField d}
    (h : M.PeakLimit u W) : W ≠ 0 := by
  rintro rfl
  have h0 := h.2.2.1
  have he : (fun x : Space d => (0:ℂ)) =ᵐ[volume] (0 : CField d) :=
    (Lp.coeFn_zero ℂ 2 volume).symm
  have hr : Rep (0 : CField d) (fun _ => 0) := ⟨continuous_const,he⟩
  exact (hr.bounded (C := 0) (fun _ => by simp)).2.not_gt h0

theorem eds_of_critical {m lam : ℝ} (hm : 0 < m) (hl : lam ≠ 0)
    (h : (edsModel m lam hm hl).CriticalPhysical (9/4) 2 (1/400)) :
    (edsModel m lam hm hl).EdSConclusion := by
  obtain ⟨hh,hβ,hq,hk,_⟩ := eds_parameters hm hl
  obtain ⟨_,_,_,_,hr,hr',_⟩ := eds_exponents hm hl
  have hκ := eds_kappa hm hl
  obtain ⟨ε,C,hε,hC,F,S,hF,_,hS⟩ := h
  have hc := Model.le_edsCost hC.le
  refine ⟨hh,hβ,hq,hκ,ε,Model.edsCost C,hε,hC.trans_le hc,F,hF,?_⟩
  intro D hD
  obtain ⟨hb,hz,hy,hne⟩ := hS D hD
  have he := (hb.enlarge (mul_le_mul_of_nonneg_right hc (dataNorm_nonneg _ _))).edsErrors
      hk hκ hr hr'
  refine ⟨S D,he,hb.edsCosine hh hk hκ hr',hz,hy,?_⟩
  intro hd
  obtain ⟨ho,hp⟩ := hne hd
  exact ⟨ho,hp,he.gradient hk hκ hp.ne_zero⟩

theorem eds_of_scattering (h : ScatteringStatement) : EdSStatement := by
  intro m lam hm hl
  obtain ⟨_,_,_,_,hp,_,hs,hb,_⟩ := eds_parameters hm hl
  obtain ⟨_,_,_,hr,_⟩ := eds_exponents hm hl
  exact eds_of_critical hm hl ((((h 3 _).2 _ hp.ge hs).2.2 hp _ _ hb hr).1)

end FLRW
