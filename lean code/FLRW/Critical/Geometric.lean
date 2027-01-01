import FLRW.Critical.Interpolation

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {d : ℕ} {s b r e η L D p q x y z : ℝ} {I : Set ℝ} {f : Amplitude d}

def geomConst (p : ℝ) := (1-exp (-p))⁻¹

lemma geomConst_id (hp : 0 < p) : geomConst p * (1-exp (-p)) = 1 :=
  inv_mul_cancel₀ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hp))).ne'

lemma geomConst_pos (hp : 0 < p) : 0 < geomConst p :=
  inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hp)))

lemma geomConst_one (hp : 0 < p) : 1 ≤ geomConst p := by
  nlinarith [geomConst_id hp,mul_pos (geomConst_pos hp) (exp_pos (-p))]

lemma geom_step (hp : 0 < p) (hq : p ≤ q) (hD : 0 ≤ D) (x : ℝ) :
    D*exp (-q*x) ≤ geomConst p * D * exp (-q*x) - geomConst p * D * exp (-q*(x+1)) := by
  have he := exp_le_exp.mpr (neg_le_neg hq)
  have hi : 1 ≤ geomConst p * (1-exp (-q)) :=
    (geomConst_id hp).symm.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left he _)
      (geomConst_pos hp).le)
  rw [mul_add,mul_one,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg hD (exp_pos (-q*x)).le)]

lemma geom_decreasing (hq : 0 ≤ q) (hD : 0 ≤ D) (h : x ≤ y) :
    D*exp (-q*y) ≤ D*exp (-q*x) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hq))) hD

theorem geom_telescope (hp : 0 < p) (hq : p ≤ q) (hD : 0 ≤ D) (hxy : x ≤ y)
    (h : ∀ t u : ℝ, x ≤ t → t ≤ u → u ≤ y → u ≤ t+1 →
      HBound r 0 (f u-f t) (D*exp (-q*t))) :
    HBound r 0 (f y-f x) (geomConst p * D * exp (-q*x)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (y-x)
  suffices ∀ n : ℕ, ∀ t ∈ Icc x y, y-t ≤ n →
      HBound r 0 (f y-f t) (geomConst p*D*exp (-q*t)) from
    this n x ⟨le_rfl,hxy⟩ hn.le
  intro m
  induction m with
  | zero =>
    intro t ht hy
    simp only [Nat.cast_zero] at hy
    exact (h t y ht.1 ht.2 le_rfl (by linarith)).mono
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD (geomConst_one hp)) (exp_pos _).le)
  | succ m ih =>
    intro t ht hy
    by_cases h1 : y ≤ t+1
    · exact (h t y ht.1 ht.2 le_rfl h1).mono
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD (geomConst_one hp)) (exp_pos _).le)
    rw [Nat.cast_succ] at hy
    have hi := ih (t+1) ⟨ht.1.trans (by linarith),le_of_not_ge h1⟩ (by linarith)
    have hi' := hi.add (h t (t+1) ht.1 (by linarith) (le_of_not_ge h1) le_rfl)
    rw [sub_add_sub_cancel] at hi'
    exact hi'.mono (by linarith only [geom_step hp hq hD t])

end FLRW
