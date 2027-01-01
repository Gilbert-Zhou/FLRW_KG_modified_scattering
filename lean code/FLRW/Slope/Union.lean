import FLRW.Slope.OnInterval

/-! Summing uses disjointness only in the outer integral. -/
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ENNReal
namespace FLRW.Slope
open Hardy
variable {g f : ℝ → ℝ} {q β : ℝ}

def lineEnergy (g : ℝ → ℝ) (q β : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (jump g q β x y)

def finitePart (f : ℝ → ℝ) := ⋃ p ∈ components f, Ioo p.1 p.2

lemma on_union (hd : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hq : 1 ≤ q) (hβ : 0 ≤ β) (hb : β < 1) :
    (∫⁻ x in finitePart f, ENNReal.ofReal (density q β |f x| |g x|)) ≤
      ENNReal.ofReal (lineCost q β) * lineEnergy g q β := by
  let G x := ∫⁻ y, ENNReal.ofReal (jump g q β x y)
  refine le_trans ?_ (mul_le_mul_right (setLIntegral_le_lintegral (finitePart f) G)
    (ENNReal.ofReal (lineCost q β)))
  unfold finitePart
  have h (F : ℝ → ℝ≥0∞) := lintegral_biUnion (μ := volume) (components_countable f)
    (fun _ _ => measurableSet_Ioo) (components_disjoint f) F
  rw [h,h G,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro p
  have hp : (p.val.1,p.val.2) ∈ components f := p.property
  refine (on_interval hd hg hq hβ hb hp).trans (mul_le_mul_right ?_ _)
  exact lintegral_mono (fun x => setLIntegral_le_lintegral _ (fun y => ENNReal.ofReal (jump g q β x y)))

end FLRW.Slope
