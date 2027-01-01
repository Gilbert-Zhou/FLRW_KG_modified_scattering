import FLRW.Scaled.Strong
import FLRW.Dyadic.Moderate

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {B α ρ μ r' ξ₀ T₀ Z : ℝ} {ξ : Space d} {p : Path d} {f : Amplitude d}

lemma growth_pos (hy : 1 ≤ y) (s r : ℝ) : 0 < growthFactor s r y := Dyadic.W_pos hy s r

lemma below_growth (he : 0 < ε) (s r C : ℝ) :
    Tendsto (fun y : ℝ => C*y^(s-ε)/growthFactor s r y) atTop (𝓝 0) := by
  obtain ⟨L,hl,hL⟩ := logWeight_le_power (half_pos he) (-r)
  have h := (tendsto_rpow_neg_atTop (half_pos he)).const_mul (|C| * L)
  rw [mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hp := zero_lt_one.trans_le hy
  have ht := growth_pos hy s r
  have hx : 0 < 1+log y := add_pos_of_pos_of_nonneg one_pos (log_nonneg hy)
  rw [norm_div,norm_mul,Real.norm_of_nonneg ht.le,Real.norm_eq_abs,
    Real.norm_of_nonneg (rpow_nonneg hp.le _),growthFactor,rpow_sub hp,
    div_mul_eq_div_div, mul_div_assoc,div_right_comm,div_self (rpow_pos_of_pos hp s).ne',
    one_div,div_eq_mul_inv,← rpow_neg hx.le,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL y hy) (by positivity))
    (abs_nonneg C)).trans_eq ?_
  rw [← rpow_neg hp.le,mul_left_comm _ L,← rpow_add hp,show -ε+ε/2 = -(ε/2) by ring,mul_assoc]

def bWeight (s r y : ℝ) (ξ : Space d) := weight s r ξ / growthFactor s r y

lemma bWeight_pos (hy : 1 ≤ y) (s r : ℝ) (ξ : Space d) :
    0 < bWeight s r y ξ := div_pos (weight_pos _ _ _) (growth_pos hy _ _)

namespace Orders
lemma positive (h : Orders s r μ r') : 0 < μ := h.elim And.left And.left

lemma le (h : Orders s r μ r') : μ ≤ s :=
  h.elim (fun ha => ha.2.le) (fun ha => ha.2.1.le)

lemma mem (h : Orders s r μ r') (hu : InH s r u) : InH μ r' u := by
  rcases h with h|h
  · exact hu.lower h.2 _
  exact (hu.weaken h.2.1.le h.2.2).1

lemma normalized (h : Orders s r μ r') :
    ∃ C : ℝ, 0 < C ∧ ∀ y x : ℝ, 1 ≤ y → y ≤ x →
      Dyadic.W μ r' x / Dyadic.W μ r' y ≤ C*(Dyadic.W s r x / Dyadic.W s r y) := by
  have h' : ∃ C : ℝ, 0 < C ∧ ∀ y x : ℝ, 1 ≤ y → y ≤ x →
      Dyadic.W (μ-s) (r'-r) x ≤ C * Dyadic.W (μ-s) (r'-r) y := by
    rcases h with h|h
    · obtain ⟨C,hC,hc⟩ := Dyadic.upper (sub_neg.mpr h.2) (r'-r)
      refine ⟨C,hC,?_⟩
      intro y x hy hx
      simpa only [Real.rpow_zero,mul_one] using hc y x hy hx
    refine ⟨1,one_pos,?_⟩
    intro y x hy hx
    rw [h.2.1,sub_self,Dyadic.W,Dyadic.W,rpow_zero,rpow_zero,one_mul,one_mul,one_mul]
    exact rpow_le_rpow_of_nonpos (by have := log_nonneg hy; linarith)
      (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le hy) hx)) (sub_nonpos.mpr h.2.2)
  obtain ⟨C,hC,hc⟩ := h'
  refine ⟨C,hC,?_⟩
  intro y x hy hx
  have e (z : ℝ) (hz : 1 ≤ z) :
      Dyadic.W (μ-s) (r'-r) z = Dyadic.W μ r' z / Dyadic.W s r z := by
    have hz' := zero_lt_one.trans_le hz
    have := log_nonneg hz
    rw [Dyadic.W,Dyadic.W,Dyadic.W,rpow_sub hz',rpow_sub (by positivity : 0 < 1+log z)]
    ring
  have h1 := hc y x hy hx
  rw [e x (hy.trans hx),e y hy,← mul_div_assoc,
    div_le_div_iff₀ (Dyadic.W_pos (hy.trans hx) _ _) (Dyadic.W_pos hy _ _)] at h1
  rw [← mul_div_assoc,div_le_div_iff₀ (Dyadic.W_pos hy _ _) (Dyadic.W_pos hy _ _)]
  linarith only [h1]

lemma high (h : Orders s r μ r') :
    ∃ C : ℝ, 0 < C ∧ ∀ {y : ℝ} {ξ : Space d}, 1 ≤ y → y ≤ bracket ξ →
      bWeight μ r' y ξ ≤ C*bWeight s r y ξ := by
  obtain ⟨C,hc,hC⟩ := h.normalized
  exact ⟨C,hc,fun {y ξ} hy hx => hC y (bracket ξ) hy hx⟩
end Orders
end FLRW.Model
