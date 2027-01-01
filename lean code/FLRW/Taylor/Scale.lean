import FLRW.Taylor.High

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {i : Fin d} {f g b : Space d → ℂ} {u : CField d} {Y j : ℝ} {x : Space d}

def rate (Y : ℝ) (i : Fin d) (g b : Space d → ℂ) (x : Space d) :=
  6*Y*‖g x‖ + 6*√(Y*maxAlong i b x)

lemma rate_nn (hy : 0 ≤ Y) (i : Fin d) (g b : Space d → ℂ) (x : Space d) :
    0 ≤ rate Y i g b x := by unfold rate; positivity

lemma remainder_point (h : LineData i u f g b)
    (hx : dirMax i (fun w => ENNReal.ofReal ‖b w‖) x < ⊤) (z : ℝ) :
    ‖increment i z f x - z • g x‖ ≤ 2*|z|^2*maxAlong i b x := by
  have hn := maxAlong_nonneg i b x
  have he (t : ℝ) (ht : t ∈ uIoc 0 z) :
      ‖g (x+t • axis i) - g x‖ ≤ 2*|z| * maxAlong i b x := by
    have hs : t ∈ Icc (-|z|) |z| :=
      (ordConnected_Icc.uIcc_subset (show (0:ℝ) ∈ Icc (-|z|) |z| from
        ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩)
        ⟨neg_abs_le z,le_abs_self z⟩) (uIoc_subset_uIcc ht)
    refine (h.second.increment h.cb hx t).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by norm_num)) hn
  rw [increment,← h.first.remainder h.cg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const he).trans_eq ?_
  rw [sub_zero]
  ring

lemma rate_estimate (h : LineData i u f g b)
    (hx : dirMax i (fun w => ENNReal.ofReal ‖b w‖) x < ⊤)
    (hy : 0 < Y) (hj : |j| ≤ 3) (z : ℝ) :
    Y*‖increment i (j*z) f x - j • (z • g x)‖ ≤ (|z| * rate Y i g b x)^2/2 := by
  have hm := maxAlong_nonneg i b x
  rw [smul_smul]
  refine (mul_le_mul_of_nonneg_left (remainder_point h hx (j*z)) hy.le).trans ?_
  have hh : 6*√(Y*maxAlong i b x) ≤ rate Y i g b x :=
    le_add_of_nonneg_left (by positivity)
  have hh' := pow_le_pow_left₀ (by positivity : 0 ≤ 6*√(Y*maxAlong i b x)) hh 2
  rw [mul_pow,sq_sqrt (by positivity)] at hh'
  rw [abs_mul,mul_pow,mul_pow]
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hj 2)
    (by positivity : 0 ≤ 4*Y*maxAlong i b x)
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg |z|),
    mul_le_mul_of_nonneg_left hh' (sq_nonneg |z|)]

end FLRW.Taylor
