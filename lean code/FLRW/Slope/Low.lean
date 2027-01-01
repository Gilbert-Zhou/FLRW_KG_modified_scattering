import FLRW.Slope.LowIntegral
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Slope
variable {d : ℕ} {i : Fin d} {g f : Space d → ℂ} {u : CField d} {S M q β : ℝ}

def lowCost (S q β : ℝ) := 2 * (2^(q-2)*diffConst (S-1) + 2^q * (2/β) * gnOne S)

lemma lowCost_pos (hs : 1 < S) (ht : S < 2) (hb : 0 < β) (q : ℝ) :
    0 < lowCost S q β := by
  have := gnOne_pos hs (by linarith)
  have := diffConst_pos (sub_pos.mpr hs) (by linarith)
  unfold lowCost
  positivity

lemma low_total (h : LineDeriv i f g)
    (hf : Rep u f) (hM : ∀ y, ‖f y‖ ≤ M) (hm : 0 < M)
    (hg : Continuous g) (hg' : MemLp g 2 volume)
    (hs : 1 < S) (ht : S < 2) (hu : InH S 0 u)
    (hb : 0 < β) (hq : 2 < q) (he : q+β = 2*S) :
    totalVar i g q β ≤ ENNReal.ofReal (lowCost S q β * M^(q-2) * dirEnergy S i u) := by
  have h1 := h.first_gn_low hf hM hg hg' hs ht hu
  obtain ⟨V,hV,hv⟩ := h.pure_first hf hg hg' (hu.mono hs.le le_rfl)
  have hl : S-1 < 1 := by linarith
  have hk : (↑(1:ℕ):ℝ) + (S-1) = S := by push_cast; ring
  have hi := (hV.diff_characterization (sub_pos.mpr hs) hl).mp (by rw [hk];exact hu) i
  obtain ⟨ha,hI,hE⟩ := hv.square hi
  rw [hV.diff_integral (sub_pos.mpr hs) hl hi,hk] at hE
  have ht' := ha.mono fun x hx => low_point hm hq hb he hx
  refine (integrate_total hg.measurable zero_le_one (by positivity : 0 ≤ (2*M)^(q-2))
    (by positivity : 0 ≤ 2^q * (2/β * M^(-β))) (squareTotal_nonneg _ _ _)
    (fun x => rpow_nonneg (norm_nonneg (g x)) (2*S)) hI h1.1 hE.le h1.2 ht').trans_eq ?_
  rw [mul_rpow (by norm_num) hm.le,lowCost]
  have hh : M^(-β) * M^(2*S-2) = M^(q-2) := by
    rw [← rpow_add hm]; congr 1; linarith
  congr 1
  linear_combination (2*(2^q*(2/β))*gnOne S*dirEnergy S i u) * hh

end FLRW.Slope
