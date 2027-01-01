import FLRW.LongRange.EnergyPaths

/-! The finite-time corrected energy, including the mixed term and its sign. -/
noncomputable section
open Real Set MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {t g : ℝ} {D : Data d} {G : Fin d → CField d}

def corrected (M : Model d) (t : ℝ) (D : Data d) (g : ℝ) :=
  M.energy t D g - M.energyCorrection t D

theorem corrected_eq (M : Model d) (t : ℝ) (D : Data d) (g : ℝ) :
    M.corrected t D g = M.E₀ t D g - M.energyPotential t D := by
  unfold corrected energy energyCorrection energyPotential
  ring

def potentialRatio (M : Model d) (e : ℝ) := M.potentialFactor * e ^ (M.k/2)

@[simp] theorem potentialRatio_zero (M : Model d) : M.potentialRatio 0 = 0 := by
  rw [potentialRatio,zero_rpow (half_pos M.k_pos).ne',mul_zero]

theorem potentialRatio_cont (M : Model d) : Continuous M.potentialRatio :=
  continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (half_pos M.k_pos).le))

theorem corrected_compare (hp : M.p ≤ M.pc) (ht : 0 ≤ t)
    (hg : WeakGradient (complexify D.1) G)
    (hs : M.potentialRatio (M.E₀ t D (gradNorm G)) ≤ 1/2) :
    M.E₀ t D (gradNorm G) / 2 ≤ M.corrected t D (gradNorm G) ∧
      M.corrected t D (gradNorm G) ≤ 3 * M.E₀ t D (gradNorm G) / 2 := by
  have hV := abs_le.mp ((energyPotential_bound hp ht hg).trans
    (mul_le_mul_of_nonneg_right hs (M.E₀_nonneg ht _ _)))
  rw [corrected_eq]
  constructor <;> linarith [hV.1,hV.2]

theorem energyRate_eq (M : Model d) (ht : 0 ≤ t) (D : Data d) (g : ℝ) :
    M.energyRate t D g = -M.α / T t * (M.speedSq t * g^2) -
      M.q / T t^3 * ‖D.1‖^2 + M.β / T t * M.energyPotential t D := by
  have h := T_pos ht
  have hm := M.p_pos
  unfold energyRate energyPotential speedSq
  rw [Real.rpow_add h, Real.rpow_add h, Real.rpow_one,neg_mul,rpow_neg h.le]
  field_simp

theorem energyRate_scaled (M : Model d) (ht : 0 ≤ t) (D : Data d) (g : ℝ) :
    T t * M.energyRate t D g =
      -M.α * (M.speedSq t * g^2) - 2 * M.energyCorrection t D + M.β * M.energyPotential t D := by
  rw [energyRate_eq M ht,energyCorrection]
  have h := T_pos ht
  field_simp

def correctedRate (M : Model d) (t : ℝ) (D : Data d) (g : ℝ) :=
  -M.α / T t * (M.speedSq t * g^2) - M.q / T t^2 * inner ℝ D.1 D.2 +
    M.β / T t * M.energyPotential t D

def localRateFactor (M : Model d) := 2 * (2*M.α + |M.q| * (2/M.m^2+2) + M.β)

theorem correctedRate_bound (hp : M.p ≤ M.pc) (ht : 0 ≤ t)
    (hg : WeakGradient (complexify D.1) G)
    (hs : M.potentialRatio (M.E₀ t D (gradNorm G)) ≤ 1/2) :
    |M.correctedRate t D (gradNorm G)| ≤ M.localRateFactor * M.corrected t D (gradNorm G) := by
  let e := M.E₀ t D (gradNorm G)
  have he : 0 ≤ e := M.E₀_nonneg ht _ _
  have ha := M.α_pos
  have hb := M.β_pos
  have hT := T_pos ht
  have hg' := M.speedSq_pos ht
  have h1 : |-M.α / T t * (M.speedSq t * gradNorm G ^ 2)| ≤ M.α * (2 * e) := by
    rw [abs_mul,abs_div,abs_neg,abs_of_pos ha,abs_of_pos hT,abs_of_nonneg
      (by positivity : 0 ≤ M.speedSq t * gradNorm G ^ 2)]
    exact mul_le_mul (div_le_self ha.le (one_le_T ht)) (M.gradient_energy ht _ _)
      (by positivity) ha.le
  have h2 : |M.q / T t ^ 2 * inner ℝ D.1 D.2| ≤ |M.q| * ((2/M.m^2+2) * e) := by
    rw [abs_mul,abs_div,abs_of_pos (sq_pos_of_pos hT)]
    refine mul_le_mul (div_le_self (abs_nonneg _) (one_le_pow₀ (one_le_T ht)))
      ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _) (abs_nonneg _)
    rw [add_mul]
    refine le_trans ?_ (add_le_add (M.position_energy ht D _) (M.velocity_energy ht D _))
    nlinarith [sq_nonneg (‖D.1‖ - ‖D.2‖),sq_nonneg ‖D.1‖,sq_nonneg ‖D.2‖]
  have h3 : |M.β / T t * M.energyPotential t D| ≤ M.β * e := by
    rw [abs_mul,abs_div,abs_of_pos hb,abs_of_pos hT]
    exact mul_le_mul (div_le_self hb.le (one_le_T ht)) ((energyPotential_bound hp ht hg).trans
      (mul_le_of_le_one_left he (hs.trans (by norm_num)))) (abs_nonneg _) hb.le
  have h4 : e ≤ 2 * M.corrected t D (gradNorm G) :=
    (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp (corrected_compare hp ht hg hs).1
  rw [correctedRate]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3).trans ?_)
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity :
    0 ≤ 2*M.α + |M.q| * (2/M.m^2+2) + M.β)
  unfold localRateFactor
  linarith only [h5]

end FLRW.Model
