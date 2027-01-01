import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
Local results for the FLRW proof manuscript. The phase acts on L² of any measure
space. The PDE estimates required to construct a scattering profile are separate.
-/
noncomputable section
open Filter MeasureTheory Topology

namespace FLRW

def phase (κ k t : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (↑(-κ * t * ‖z‖ ^ k) * Complex.I)

@[simp] theorem norm_phase (κ k t : ℝ) (z : ℂ) : ‖phase κ k t z‖ = ‖z‖ := by
  rw [phase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

@[simp] theorem phase_zero (κ k : ℝ) (z : ℂ) : phase κ k 0 z = z := by
  simp [phase]

theorem phase_add (κ k s t : ℝ) (z : ℂ) :
    phase κ k s (phase κ k t z) = phase κ k (s + t) z := by
  unfold phase at *
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc,
    ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  have h : -κ * t * ‖z‖ ^ k + -κ * s * ‖z‖ ^ k = -κ * (s+t) * ‖z‖ ^ k := by ring
  rw [h]

theorem phase_dist_eq (κ k t : ℝ) {u v : ℂ} (h : ‖u‖ = ‖v‖) :
    ‖phase κ k t u - phase κ k t v‖ = ‖u-v‖ := by
  rw [phase, phase, h, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

section Profiles
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable (κ k : ℝ) (hk : 0 < k)

theorem continuous_phase (t : ℝ) (hk' : 0 < k) : Continuous (phase κ k t) := by
  have h : Continuous (fun z : ℂ => ‖z‖ ^ k) :=
    continuous_norm.rpow_const (fun _ => Or.inr hk'.le)
  unfold phase
  fun_prop

include hk in
theorem phase_mem (t : ℝ) (f : Lp ℂ 2 μ) :
    MemLp (fun x => phase κ k t (f x)) 2 μ := by
  apply (Lp.memLp f).of_le
  · exact (continuous_phase κ k t hk).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  · exact Eventually.of_forall fun x => (norm_phase κ k t (f x)).le

def rotate (t : ℝ) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (phase_mem κ k hk t f).toLp _

theorem rotate_ae (t : ℝ) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, rotate κ k hk t f x = phase κ k t (f x) :=
  (phase_mem κ k hk t f).coeFn_toLp

theorem rotate_add (s t : ℝ) (f : Lp ℂ 2 μ) :
    rotate κ k hk s (rotate κ k hk t f) = rotate κ k hk (s+t) f := by
  apply Lp.ext
  filter_upwards [rotate_ae κ k hk s (rotate κ k hk t f),
    rotate_ae κ k hk t f, rotate_ae κ k hk (s+t) f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, phase_add]

/-- Two terminal profiles whose prescribed rotations approach one another coincide.
No L-infinity bound or evaluation at an exceptional spatial point is needed. -/
theorem profile_unique {u v : Lp ℂ 2 μ}
    (h : Tendsto (fun t : ℝ => ‖rotate κ k hk t u - rotate κ k hk t v‖) atTop (𝓝 0)) :
    u = v := by
  let U := (Lp.memLp u).norm.toLp _
  let V := (Lp.memLp v).norm.toLp _
  have hu : ∀ᵐ x ∂μ, U x = ‖u x‖ := (Lp.memLp u).norm.coeFn_toLp
  have hv : ∀ᵐ x ∂μ, V x = ‖v x‖ := (Lp.memLp v).norm.coeFn_toLp
  have hUV : U = V := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    apply ge_of_tendsto' h
    intro t
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu, hv, Lp.coeFn_sub U V, rotate_ae κ k hk t u,
      rotate_ae κ k hk t v, Lp.coeFn_sub (rotate κ k hk t u) (rotate κ k hk t v)]
      with x hx hy hz h₁ h₂ h₃
    rw [hz, h₃, Pi.sub_apply, Pi.sub_apply, hx, hy, h₁, h₂, Real.norm_eq_abs]
    simpa only [norm_phase] using
      abs_norm_sub_norm_le (phase κ k t (u x)) (phase κ k t (v x))
  have he : ∀ᵐ x ∂μ, ‖u x‖ = ‖v x‖ := by
    filter_upwards [hu, hv] with x hx hy
    rw [← hx, ← hy, hUV]
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto' h
  intro t
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he, Lp.coeFn_sub u v, rotate_ae κ k hk t u,
    rotate_ae κ k hk t v, Lp.coeFn_sub (rotate κ k hk t u) (rotate κ k hk t v)]
    with x hx hz h₁ h₂ h₃
  rw [hz, h₃, Pi.sub_apply, Pi.sub_apply, h₁, h₂, phase_dist_eq κ k t hx]

/-- Uniqueness directly in the norm topology, with no rate of approach. -/
theorem profile_unique_of_asymptotic {u v : Lp ℂ 2 μ} {a : ℝ → Lp ℂ 2 μ}
    (hu : Tendsto (fun t => a t - rotate κ k hk t u) atTop (𝓝 0))
    (hv : Tendsto (fun t => a t - rotate κ k hk t v) atTop (𝓝 0)) :
    u = v := by
  apply profile_unique κ k hk
  simpa only [sub_sub_sub_cancel_left, sub_zero, norm_zero] using (hv.sub hu).norm

/-- A translating phase orbit can have a strong limit only if every shift
for which the translated orbit has the same limit fixes its profile. -/
theorem rotate_fixed_of_limits {u w : Lp ℂ 2 μ} {y : ℝ}
    (h : Tendsto (fun t => rotate κ k hk t u) atTop (𝓝 w))
    (hy : Tendsto (fun t => rotate κ k hk (t+y) u) atTop (𝓝 w)) :
    rotate κ k hk y u = u := by
  apply profile_unique κ k hk
  simpa only [rotate_add, sub_self, norm_zero] using (hy.sub h).norm

/-- Strong convergence of the pure rotation forces the profile to vanish.
Countable positive shifts suffice, so this needs no pointwise upper bound. -/
theorem rotate_limit_zero {u w : Lp ℂ 2 μ} (hκ : κ ≠ 0)
    (h : Tendsto (fun t => rotate κ k hk t u) atTop (𝓝 w)) :
    u = 0 := by
  have hfix : ∀ᵐ x ∂μ, ∀ n : ℕ, phase κ k (1 / (n + 1 : ℝ)) (u x) = u x := by
    apply ae_all_iff.mpr
    intro n
    let y := 1 / (n + 1 : ℝ)
    have hy : 0 < y := by unfold y; positivity
    have hs : Tendsto (fun t : ℝ => t + y) atTop atTop :=
      tendsto_atTop_mono (fun t => le_add_of_nonneg_right hy.le) tendsto_id
    have heq : rotate κ k hk y u = u :=
      rotate_fixed_of_limits κ k hk h (h.comp hs)
    have ha := rotate_ae κ k hk y u
    rw [heq] at ha
    exact ha.mono fun x hx => hx.symm
  apply Lp.ext
  filter_upwards [hfix, (Lp.coeFn_zero ℂ 2 μ)] with x hx hz
  rw [hz, Pi.zero_apply]
  by_contra hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (|-κ * ‖u x‖ ^ k| / Real.pi)
  have hd : 0 < (n + 1 : ℝ) := by positivity
  have hr : 0 < ‖u x‖ ^ k := Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) k
  let a : ℝ := -κ * (1 / (n + 1 : ℝ)) * ‖u x‖ ^ k
  have hab : |a| < Real.pi := by
    have ha : a = -κ * ‖u x‖ ^ k / (n + 1 : ℝ) := by unfold a; ring
    rw [ha, abs_div, abs_of_pos hd, div_lt_iff₀ hd]
    linarith [(div_lt_iff₀ Real.pi_pos).mp hn', Real.pi_pos]
  have hexp : Complex.exp (↑a * Complex.I) = Complex.exp 0 := by
    rw [Complex.exp_zero]
    apply mul_left_cancel₀ hn
    rw [mul_one]
    exact hx n
  have hi : ((a : ℂ) * Complex.I).im = a := by simp
  have ha0 : (a : ℂ) * Complex.I = 0 :=
    Complex.exp_inj_of_neg_pi_lt_of_le_pi (by rw [hi]; exact (abs_lt.mp hab).1)
      (by rw [hi]; exact (abs_lt.mp hab).2.le)
      (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) hexp
  have ha1 : a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hκ) (one_div_ne_zero hd.ne')) hr.ne'
  exact ha1 (by rw [← hi, ha0]; rfl)

end Profiles

/-- Absorb the quadratic error before taking the supremum over bands. -/
theorem absorb_sup {D x c e : ℝ} (hx : 0 ≤ x) (hc : c ≤ 1/2)
    (he : 0 ≤ e) (h : D^2 - x^2 ≤ c*D^2 + e*D) :
    D ≤ 2*x + 2*e := by
  by_contra! hD
  have hpos : 0 < D := by linarith
  have h1 : 0 < D * (D - 2*x - 2*e) := mul_pos hpos (by linarith)
  have h2 : 0 ≤ x * (D - x) := mul_nonneg hx (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg D)]

/-- Weighted norms may already include the factor 2^(sj) (1+j)^r.
Only summability of the squared error is assumed. -/
theorem band_summable_iff {a b e : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ j, |a j - b j| ≤ a j / 2 + e j)
    (he : Summable (fun j => (e j)^2)) :
    Summable (fun j => (a j)^2) ↔ Summable (fun j => (b j)^2) := by
  constructor
  · intro hs
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg (b j)) ?_
      ((hs.mul_left 8).add (he.mul_left 8))
    intro j
    have h1 := (abs_le.mp (h j)).1
    have h0 := (abs_le.mp (h j)).2
    have h2 : b j ≤ 2*(a j + e j) := by linarith [ha j]
    have h3 := pow_le_pow_left₀ (hb j) h2 2
    change b j ^ 2 ≤ 8 * a j ^ 2 + 8 * e j ^ 2
    nlinarith [sq_nonneg (a j - e j)]
  · intro hs
    refine Summable.of_nonneg_of_le (fun j => sq_nonneg (a j)) ?_
      ((hs.mul_left 8).add (he.mul_left 8))
    intro j
    have h1 := (abs_le.mp (h j)).2
    have h2 : a j ≤ 2*(b j + e j) := by linarith
    have h3 := pow_le_pow_left₀ (ha j) h2 2
    change a j ^ 2 ≤ 8 * b j ^ 2 + 8 * e j ^ 2
    nlinarith [sq_nonneg (b j - e j)]

theorem eds_rates :
    let ρ := fun r : ℝ => (1/6) * 2 * (1 - r / (9/4))
    ρ 0 = 1/3 ∧ ρ (13/8) = 5/54 ∧ ρ 2 = 1/27 ∧
    1/400 < ρ 2 / 10 ∧ 1/4 < ρ 0 - 3*(1/400) ∧
    1/16 < ρ (13/8) - 3*(1/400) ∧ (13:ℝ)/8 < 9/4 - 1/2 := by
  norm_num

end FLRW

