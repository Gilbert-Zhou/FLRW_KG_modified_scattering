import FLRW.Taylor.Identity

/-! The third forward difference, expanded at its base point. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {f : Space d → ℂ} {u : CField d} {S : ℝ}

def increment (i : Fin d) (z : ℝ) (f : Space d → ℂ) (x : Space d) :=
  f (x + z • axis i) - f x

def triple (i : Fin d) (f : Space d → ℂ) (x : Space d) (z : ℝ) :=
  increment i z (increment i z (increment i z f)) x

lemma triple_eq (i : Fin d) (f : Space d → ℂ) (x : Space d) (z : ℝ) :
    triple i f x z = increment i (3*z) f x - 3 * increment i (2*z) f x +
      3 * increment i z f x := by
  have h2 : x + z • axis i + z • axis i = x + (2*z) • axis i := by
    rw [add_assoc,← add_smul,two_mul]
  have h3 : x + (2*z) • axis i + z • axis i = x + (3*z) • axis i := by
    rw [add_assoc,← add_smul,show 2*z+z=3*z by ring]
  simp only [triple,increment,h2,h3]
  ring

lemma triple_cont (i : Fin d) (hf : Continuous f) : Continuous (Function.uncurry (triple i f)) := by
  unfold Function.uncurry triple increment
  fun_prop

lemma increment_rep (hf : Rep u f) (i : Fin d) (z : ℝ) :
    Rep (stepDiff i u z) (increment i z f) := by
  have hc := hf.1
  exact ⟨by unfold increment; fun_prop,(hf.stepDiff i z).symm⟩

lemma triple_realizes (hf : Rep u f) (i : Fin d) : Realizes i u third (triple i f) := by
  intro z
  let v := stepDiff i u z
  let w := stepDiff i v z
  have hv := increment_rep hf i z
  have hw := increment_rep hv i z
  refine ⟨stepDiff i w z,(increment_rep hw i z).2,?_⟩
  filter_upwards [stepDiff_ft i w z,stepDiff_ft i v z,stepDiff_ft i u z]
    with ξ h1 h2 h3
  change FT (stepDiff i w z) ξ = third (z*ξ i) * FT u ξ
  change FT w ξ = (phasor (z * ξ i) - 1) * FT v ξ at h2
  change FT v ξ = (phasor (z * ξ i) - 1) * FT u ξ at h3
  rw [h1,h2,h3,third]
  ring

lemma triple_upper (hf : Rep u f) (i : Fin d) (hs : 0 < S) (ht : S < 3)
    (hu : InH S 0 u) :
    energy S (triple i f) ≤ ENNReal.ofReal (moment third S * hNorm S 0 u^2) :=
  (triple_realizes hf i).upper (triple_cont i hf.1) hs third_cont third_zero (third_int hs ht) hu

end FLRW.Taylor
