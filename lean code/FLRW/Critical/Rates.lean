import FLRW.Critical.Geometric
import FLRW.Average.High
import FLRW.Composition.LogRotation
import FLRW.Flow.PhysicalRate

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

def margin (M : Model d) (s b : ℝ) := 7 * M.ρ s b / 10

lemma Rate.margin_pos (h : M.Rate s b η) : 0 < M.margin s b := by
  unfold margin
  linarith [h.1,h.2]

lemma Rate.margin_le (h : M.Rate s b η) (hs : 0 < s) (hr : r ≤ b) :
    M.margin s b ≤ M.ρ s r - 3*η := by
  unfold margin
  linarith [h.2,M.ρ_anti hs hr]

lemma Rate.margin_le_two (h : M.Rate s b η) (hs : 0 < s) (hr : r ≤ b) :
    M.margin s b ≤ M.ρ s r - 2*η := by
  linarith [h.margin_le hs hr,h.1]

lemma Regular.lower (h : M.Regular s) (hb : Suborder d s b) : M.Regular b :=
  ⟨hb.1,hb.2.trans h.2⟩

lemma cubic_exp_bound (he : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ y ≥ (0:ℝ), (1+y)^3 ≤ A*exp (η*y) := by
  refine ⟨(1+3/η)^3,by positivity,?_⟩
  intro t ht
  let w := η*t/3
  have hw : 0 ≤ w := by unfold w; positivity
  have h1 := Real.add_one_le_exp w
  have h2 : t ≤ 3/η*exp w := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he]
    unfold w at *
    linarith
  have h3 : 1+t ≤ (1+3/η)*exp w := by linarith
  refine (pow_le_pow_left₀ (by positivity) h3 3).trans_eq ?_
  rw [mul_pow,← exp_nat_mul,show (3:ℕ)*w = η*t by unfold w; push_cast; ring]

lemma rotFactor_exp (M : Model d) (hL : 0 ≤ L) (hl : L ≤ 1)
    (ht : |t| ≤ y) (hA : ∀ y ≥ (0:ℝ), (1+y)^3 ≤ A*exp (η*y)) :
    M.rotFactor t L ≤ A * exp (η*y) := by
  have h := (abs_nonneg t).trans ht
  apply le_trans _ (hA y h)
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) (M.unit_pow hl hL)).trans ht)) 3

end FLRW.Model
