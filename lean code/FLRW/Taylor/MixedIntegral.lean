import FLRW.Taylor.PureIntegral

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace FLRW.Taylor
variable {d : ℕ} {S A B Y γ : ℝ} {i : Fin d} {g b : Space d → ℂ}

def rateCost (S Y A B : ℝ) :=
  2^(2*S) * ((6*Y)^(2*S) * A + (36*Y)^S * B)

lemma rate_power (hy : 0 ≤ Y) (hs : 0 < S) (x : Space d) (i : Fin d) (g b : Space d → ℂ) :
    rate Y i g b x ^ (2*S) ≤ 2^(2*S) * ((6*Y)^(2*S) * ‖g x‖^(2*S) +
      (36*Y)^S * maxAlong i b x ^ S) := by
  have hn := maxAlong_nonneg i b x
  have hh := Hardy.pow_triangle (rate_nn hy i g b x) (by positivity : 0 ≤ 6*Y*‖g x‖)
    (by positivity : 0 ≤ 6*√(Y*maxAlong i b x)) le_rfl (by positivity : 0 ≤ 2*S)
  have he : (6*√(Y*maxAlong i b x))^(2*S) = (36*Y)^S * maxAlong i b x ^ S := by
    rw [← mul_rpow (by positivity) hn,show 2*S=(↑(2:ℕ):ℝ)*S by norm_num,
      rpow_natCast_mul (by positivity),mul_pow,sq_sqrt (by positivity)]
    congr 1
    ring
  rwa [he,mul_rpow (by positivity : 0 ≤ 6*Y) (norm_nonneg _)] at hh

lemma rate_meas (i : Fin d) (Y : ℝ) (hg : Continuous g) (hb : Continuous b) :
    Measurable (rate Y i g b) := by
  have hm := maxAlong_meas i hb.measurable
  unfold rate
  fun_prop

lemma rate_mass (hy : 0 ≤ Y) (hs : 0 < S) (hg : Continuous g) (hb : Continuous b)
    (h1 : PowerBound (2*S) g A) (h2 : Mass (fun x => (maxAlong i b x)^S) B) :
    Mass (fun x => rate Y i g b x ^ (2*S)) (rateCost S Y A B) := by
  have hn := (h1.1.const_mul ((6*Y)^(2*S))).add (h2.1.const_mul ((36*Y)^S))
  have hr := hn.const_mul (2^(2*S))
  have hi : Integrable (fun x => rate Y i g b x ^ (2*S)) := by
    refine hr.mono' ((rate_meas i Y hg hb).pow_const (2*S)).aestronglyMeasurable ?_
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (rate_nn hy _ _ _ _) _)]
    exact rate_power hy hs _ _ _ _
  refine ⟨hi,(integral_mono hi hr (fun x => rate_power hy hs _ _ _ _)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (h1.1.const_mul _) (h2.1.const_mul _),
    integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1.2 (by positivity))
    (mul_le_mul_of_nonneg_left h2.2 (by positivity))) (by positivity)

lemma mixed_bound (hy : 0 ≤ Y) (hs : 0 < S) (ht : S < 2+γ)
    (hg : Continuous g) (hb : Continuous b) (h1 : PowerBound (2*S) g A)
    (h2 : Mass (fun x => (maxAlong i b x)^S) B) :
    SquareBound S (mixed γ Y i g b) (splitCost S (2+γ) 0 * rateCost S Y A B) := by
  have hm : Measurable (Function.uncurry (mixed γ Y i g b)) := by
    have hr := rate_meas i Y hg hb
    exact (splitPow_meas _ _ _).comp (by fun_prop)
  refine SquareBound.of_mass hm (splitCost_pos ht hs).le
    (fun x => rpow_nonneg (rate_nn hy i g b x) (2*S)) (rate_mass hy hs hg hb h1 h2) ?_
  refine .of_forall fun x => ?_
  unfold mixed
  simpa only [one_rpow,one_mul] using split_integral hs ht hs zero_le_one
    (rate_nn hy i g b x) (by norm_num)

end FLRW.Taylor
