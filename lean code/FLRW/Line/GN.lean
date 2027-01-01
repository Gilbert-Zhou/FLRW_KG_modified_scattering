import FLRW.Line.DirNorm

/-! The two Gagliardo–Nirenberg bounds of §2.3 for all orders needed later. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {i : Fin d} {S M : ℝ} {g f b : Space d → ℂ} {u : CField d}

theorem LineDeriv.dir_gn_one (h : LineDeriv i f g) (h' : LineDeriv i g b)
    (hf : Rep u f) (hM : ∀ y, ‖f y‖ ≤ M)
    (hg : Continuous g) (hm : MemLp g 2 volume)
    (hb : Continuous b) (hm' : MemLp b 2 volume)
    (hs : 1 < S) (hs' : S < 3) (hu : InH S 0 u) :
    ∃ V, PureDerivs 1 u V ∧ Rep (V i) g ∧
      QBound (2*S) (V i) ((gnOne S)^(1/(2*S)) * M^(1-1/S) *
        ‖absD hu (zero_lt_one.trans hs).le i‖^(1/S)) := by
  obtain ⟨V,hV,hv⟩ := h.pure_first hf hg hm (hu.mono hs.le le_rfl)
  have hs0 := zero_lt_one.trans hs
  have ht := (h.first_gn h' hf hM hg hm hb hm' hs hs' hu).gn_norm hv hu hs0.le
    ((norm_nonneg _).trans (hM 0)) (by positivity) (gnOne_pos hs hs').le
  rw [show 2/(2*S) = 1/S by field_simp] at ht
  exact ⟨V,hV,hv,ht⟩

theorem LineDeriv.dir_gn_two (h : LineDeriv i f g) (h' : LineDeriv i g b)
    (hf : Rep u f) (hM : ∀ y, ‖f y‖ ≤ M)
    (hg : Continuous g) (hm : MemLp g 2 volume)
    (hb : Continuous b) (hm' : MemLp b 2 volume)
    (hs : 2 ≤ S) (hs' : S < 3) (hu : InH S 0 u) :
    ∃ V, PureDerivs 2 u V ∧ Rep (V i) b ∧
      QBound S (V i) ((gnTwo S)^(1/S) * M^(1-2/S) *
        ‖absD hu (by linarith) i‖^(2/S)) := by
  obtain ⟨V,hV,hv⟩ := h.pure_second h' hf hg hm hb hm' (hu.mono hs le_rfl)
  exact ⟨V,hV,hv,(h.second_gn h' hf hM hg hm hb hm' hs hs' hu).gn_norm hv hu
    (by linarith) ((norm_nonneg _).trans (hM 0)) (by linarith) (gnTwo_pos hs hs').le⟩

end FLRW
