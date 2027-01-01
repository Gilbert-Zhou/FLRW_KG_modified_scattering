import FLRW.Line.TwoGN

noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {i : Fin d} {S M : ℝ} {g f b : Space d → ℂ} {u : CField d}

theorem LineDeriv.first_gn_low (h : LineDeriv i f g)
    (hf : Rep u f) (hM : ∀ y, ‖f y‖ ≤ M)
    (hg : Continuous g) (hm : MemLp g 2 volume)
    (hs : 1 < S) (hs' : S < 2) (hu : InH S 0 u) :
    PowerBound (2*S) g (gnOne S * M^(2*S-2) * dirEnergy S i u) := by
  obtain ⟨V,hV,hv⟩ := h.pure_first hf hg hm (hu.mono hs.le le_rfl)
  have h₁ : 1+(S-1) = S := by ring
  have ht := h.gn_low hM (sub_pos.mpr hs) (by linarith) (by rw [h₁]; exact hu) hV hv
  rw [h₁] at ht
  rw [gnOne,ite_eq_left hs']
  exact ht

theorem LineDeriv.first_gn (h : LineDeriv i f g) (h' : LineDeriv i g b)
    (hf : Rep u f) (hM : ∀ y, ‖f y‖ ≤ M)
    (hg : Continuous g) (hm : MemLp g 2 volume)
    (hb : Continuous b) (hm' : MemLp b 2 volume)
    (hs : 1 < S) (hs' : S < 3) (hu : InH S 0 u) :
    PowerBound (2*S) g (gnOne S * M^(2*S-2) * dirEnergy S i u) := by
  rcases lt_or_ge S 2 with he|he
  · exact h.first_gn_low hf hM hg hm hs he hu
  have h0 := (norm_nonneg _).trans (hM 0)
  have hh := h.second_gn h' hf hM hg hm hb hm' he hs' hu
  obtain ⟨hi,hj⟩ := h.first_of_second hg h' hb hM hs hh.1
  refine ⟨hi,hj.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh.2
    (maxCost_pos hs).le) (by positivity : 0 ≤ (16*M)^S)).trans_eq ?_)⟩
  rw [gnOne,ite_eq_right (not_lt.mpr he),Real.mul_rpow (by norm_num) h0,
    show 2*S-2 = S + (S-2) by ring,rpow_add_of_nonneg h0 (by linarith) (by linarith)]
  ring

theorem PowerBound.isotropic {p K : ℝ} (h : PowerBound p g (K * dirEnergy S i u))
    (hk : 0 ≤ K) (hs : 0 ≤ S) (hu : InH S 0 u) :
    PowerBound p g (K * hNorm S 0 u ^ 2) :=
  h.mono (mul_le_mul_of_nonneg_left (hu.direction hs i).2 hk)

end FLRW
