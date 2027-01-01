import FLRW.Analysis.InterpolateLimit
import FLRW.ParameterFacts

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable {u : CField d} {D e : ℝ}

lemma loss_pos (M : Model d) (hr : 0 ≤ r) (hs : r < s) : 0 < M.k * (1-r/s) :=
  mul_pos M.k_pos (sub_pos.mpr ((div_lt_one (hr.trans_lt hs)).mpr hs))

lemma ρ_scale (M : Model d) (s r : ℝ) : M.ρ s r = M.ρ s 0 * (1-r/s) := by
  simp only [ρ,zero_div,sub_zero,mul_one]

lemma step_scale (M : Model d) (hr : 0 ≤ r) (hs : r < s)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (e x : ℝ) :
    (D*L^M.k*exp (-(M.ρ s 0-e)*x))^(1-r/s)*(D*exp (e*x))^(r/s) =
      D*L^(M.k*(1-r/s))*exp (-(M.ρ s r-e)*x) := by
  have h1 := div_nonneg hr (hr.trans_lt hs).le
  have h2 := sub_nonneg.mpr ((div_le_one (hr.trans_lt hs)).mpr hs.le)
  have he : D^(1-r/s)*D^(r/s) = D := by
    rw [← Real.rpow_add_of_nonneg hD h2 h1,sub_add_cancel,Real.rpow_one]
  rw [Real.mul_rpow (by positivity) (exp_pos _).le,Real.mul_rpow hD (by positivity),
    Real.mul_rpow hD (exp_pos _).le,← Real.rpow_mul hL,← Real.exp_mul,← Real.exp_mul]
  calc
    _ = (D^(1-r/s)*D^(r/s))*L^(M.k*(1-r/s))*
        (exp ((-(M.ρ s 0-e)*x)*(1-r/s))*exp ((e*x)*(r/s))) := by ring
    _ = _ := by rw [he,← Real.exp_add,M.ρ_scale s r]; congr 1; congr 1; ring

theorem step_interp (M : Model d) (hr : 0 ≤ r) (hs : r < s) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hu : HBound s 0 u (D*exp (e*x))) (h : ‖u‖ ≤ D*L^M.k*exp (-(M.ρ s 0-e)*x)) :
    HBound r 0 u (D*L^(M.k*(1-r/s))*exp (-(M.ρ s r-e)*x)) := by
  apply (hBound_interp hr hs hu).mono
  rw [← M.step_scale hr hs hD hL e x]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) h
    (sub_nonneg.mpr ((div_le_one (hr.trans_lt hs)).mpr hs.le))) (by positivity)

end FLRW.Model
