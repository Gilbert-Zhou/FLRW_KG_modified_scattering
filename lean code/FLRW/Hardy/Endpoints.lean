import FLRW.Hardy.Reflection

/-! Distance to both endpoints, with a constant independent of the interval. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Hardy
variable {g : ℝ → ℝ} {a b q β : ℝ}

def boundary (a b x : ℝ) := min (x-a) (b-x)

lemma boundary_pos {x : ℝ} (hx : x ∈ Ioo a b) : 0 < boundary a b x :=
  lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)

def hardyCost (q β : ℝ) := leftCost q β + leftCost q β

lemma hardyCost_pos (q β : ℝ) : 0 < hardyCost q β :=
  add_pos (leftCost_pos q β) (leftCost_pos q β)

theorem hardyMeanZero (hg : Continuous g) (hq : 1 ≤ q) (hβ : 0 ≤ β) (hb : β < 1)
    (hab : a < b) (hm : (∫ y in Ioo a b, g y) = 0) :
    (∫⁻ x in Ioo a b, ENNReal.ofReal (|g x| ^ q * (boundary a b x) ^ (-β))) ≤
      ENNReal.ofReal (hardyCost q β) * energy g q β a b := by
  have hm' : Measurable (fun x => ENNReal.ofReal (weight g q β a x)) := by
    unfold weight
    fun_prop
  have he := add_le_add (left_extended hg hq hβ hb hab hm) (right_extended hg hq hβ hb hab hm)
  rw [← lintegral_add_left hm',← add_mul,← ENNReal.ofReal_add (leftCost_pos q β).le
    (leftCost_pos q β).le] at he
  refine le_trans (lintegral_mono fun x => ?_) he
  unfold boundary
  rcases le_total (x-a) (b-x) with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right bot_le
  rw [min_eq_right h]; exact le_add_of_nonneg_left bot_le

end FLRW.Hardy
