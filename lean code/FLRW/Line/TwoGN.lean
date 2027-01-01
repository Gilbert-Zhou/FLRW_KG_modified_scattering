import FLRW.Line.GNBounds
import FLRW.Line.SecondWeak

/-! The second directional derivative bound for 2 ≤ S < 3.
At the integer endpoint only Plancherel is used. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {i : Fin d} {S M : ℝ} {g f b : Space d → ℂ} {u : CField d}

def gnTwo (S : ℝ) : ℝ := if S = 2 then 1 else 48^S * diffConst (S-2)
def gnOne (S : ℝ) : ℝ := if S < 2 then 48^(2*S) * diffConst (S-1) else
  16^S * maxCost S * gnTwo S

theorem gnTwo_pos (hs : 2 ≤ S) (hs' : S < 3) : 0 < gnTwo S := by
  unfold gnTwo
  split
  · exact zero_lt_one
  · next h => exact mul_pos (by positivity) (diffConst_pos (sub_pos.mpr (lt_of_le_of_ne hs (Ne.symm h))) (by linarith))

theorem gnOne_pos (hs : 1 < S) (hs' : S < 3) : 0 < gnOne S := by
  unfold gnOne
  split
  · next h => exact mul_pos (by positivity) (diffConst_pos (by linarith) (by linarith))
  · next h => exact mul_pos (mul_pos (by positivity) (maxCost_pos hs)) (gnTwo_pos (by linarith) hs')

theorem LineDeriv.second_gn (h : LineDeriv i f g) (h' : LineDeriv i g b)
    (hf : Rep u f) (hM : ∀ y, ‖f y‖ ≤ M)
    (hg : Continuous g) (hm : MemLp g 2 volume)
    (hb : Continuous b) (hm' : MemLp b 2 volume)
    (hs : 2 ≤ S) (hs' : S < 3) (hu : InH S 0 u) :
    PowerBound S b (gnTwo S * M^(S-2) * dirEnergy S i u) := by
  obtain ⟨V,hV,hv⟩ := h.pure_second h' hf hg hm hb hm' (hu.mono hs le_rfl)
  rcases eq_or_lt_of_le hs with he|he
  · subst S
    have hi := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hm'
    simp only [PowerBound,rpow_two,gnTwo,ite_true,sub_self,rpow_zero,one_mul]
    refine ⟨hi,?_⟩
    have hy := (hV.energy i).2
    norm_num at hy
    rw [hv.norm_sq,hy]
  have h₁ : 2+(S-2) = S := by ring
  have ht := h.gn_high hg h' hM (sub_pos.mpr he) (by linarith) (by rw [h₁]; exact hu) hV hv
  rw [h₁] at ht
  rw [gnTwo,ite_eq_right he.ne']
  exact ht

end FLRW
