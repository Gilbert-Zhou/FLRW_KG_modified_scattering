import FLRW.Linear.LocalEnergy
import FLRW.Linear.Iso

/-! Equivalence between the physical Sobolev pair and action spaces on a compact interval. -/
noncomputable section
open Real MeasureTheory
namespace FLRW
variable {d : ℕ} {s r t R : ℝ} {u v : Data d}

def InWeightedData (s r : ℝ) (u : Data d) : Prop :=
  InH (s+1/2) r (complexify u.1) ∧ InH (s-1/2) r (complexify u.2)

theorem hDensity_meas (s r : ℝ) (f : CField d) :
    AEStronglyMeasurable (hDensity s r f) volume :=
  ((continuous_weight s r).aestronglyMeasurable.pow 2).mul ((Lp.aestronglyMeasurable _).norm.pow 2)

theorem dataDensity_meas (s r : ℝ) (u : Data d) :
    AEStronglyMeasurable (dataDensity s r u) volume := by
  have he := funext (dataDensity_eq s r u)
  rw [he]
  exact (hDensity_meas _ _ _).add (hDensity_meas _ _ _)

theorem inWeightedData_iff : InWeightedData s r u ↔ Integrable (dataDensity s r u) := by
  rw [InWeightedData,inH_iff_density,inH_iff_density]
  constructor
  · rintro ⟨h1,h2⟩
    rw [funext (dataDensity_eq s r u)]
    exact h1.add h2
  · intro h
    constructor
    · apply h.mono' (hDensity_meas _ _ _)
      filter_upwards with ξ
      rw [dataDensity_eq,Real.norm_eq_abs,abs_of_nonneg (hDensity_nonneg _ _ _ _)]
      exact le_add_of_nonneg_right (hDensity_nonneg _ _ _ _)
    · apply h.mono' (hDensity_meas _ _ _)
      filter_upwards with ξ
      rw [dataDensity_eq,Real.norm_eq_abs,abs_of_nonneg (hDensity_nonneg _ _ _ _)]
      exact le_add_of_nonneg_left (hDensity_nonneg _ _ _ _)

theorem InWeightedData.integral (h : InWeightedData s r u) :
    (∫ ξ, dataDensity s r u ξ) =
      hNorm (s+1/2) r (complexify u.1) ^ 2 + hNorm (s-1/2) r (complexify u.2) ^ 2 := by
  rw [funext (dataDensity_eq s r u),integral_add h.1.integrable_density h.2.integrable_density,
    hNorm_sq h.1,hNorm_sq h.2]

theorem InData.sub (h : InData s u) (h' : InData s v) : InData s (u-v) := by
  simp only [InData,Prod.fst_sub,Prod.snd_sub,map_sub]
  exact ⟨h.1.sub h'.1,h.2.sub h'.2⟩

theorem dataNorm_nonneg (s : ℝ) (u : Data d) : 0 ≤ dataNorm s u :=
  add_nonneg (hNorm_nonneg _ _ _) (hNorm_nonneg _ _ _)

theorem dataNorm_le_sq (hu : InData s u) :
    dataNorm s u ^ 2 ≤ 2 * ∫ ξ, dataDensity s 0 u ξ := by
  rw [InWeightedData.integral (show InWeightedData s 0 u from hu),dataNorm]
  nlinarith [sq_nonneg (hNorm (s+1/2) 0 (complexify u.1) - hNorm (s-1/2) 0 (complexify u.2))]

theorem sq_le_dataNorm (hu : InData s u) :
    (∫ ξ, dataDensity s 0 u ξ) ≤ dataNorm s u ^ 2 := by
  rw [InWeightedData.integral (show InWeightedData s 0 u from hu),dataNorm]
  nlinarith [mul_nonneg (hNorm_nonneg (s+1/2) 0 (complexify u.1))
    (hNorm_nonneg (s-1/2) 0 (complexify u.2))]

namespace Model
variable {M : Model d} {w : CField d}

theorem actionDensity_le_data (M : Model d) (ht : 0 ≤ t) (hR : t ≤ R) (s r : ℝ)
    (u : Data d) (ξ : Space d) :
    M.actionDensity s r t u ξ ≤ M.localUpper R * dataDensity s r u ξ := by
  rw [M.actionDensity_eq,dataDensity,mul_left_comm (M.localUpper R)]
  exact mul_le_mul_of_nonneg_left (M.cost_local_upper ht hR ξ _) (sq_nonneg _)

theorem dataDensity_le_action (M : Model d) (ht : 0 ≤ t) (hR : t ≤ R) (s r : ℝ)
    (u : Data d) (ξ : Space d) :
    dataDensity s r u ξ ≤ M.localLower R * M.actionDensity s r t u ξ := by
  rw [M.actionDensity_eq,dataDensity,mul_left_comm (M.localLower R)]
  exact mul_le_mul_of_nonneg_left (M.cost_local_lower ht hR ξ _) (sq_nonneg _)

theorem action_iff_weighted (ht : 0 ≤ t) :
    M.InAction s r t u ↔ InWeightedData s r u := by
  rw [inWeightedData_iff,InAction]
  constructor
  · intro h
    apply (h.const_mul (M.localLower t)).mono' (dataDensity_meas _ _ _)
    filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (dataDensity_nonneg _ _ _ _)]
    exact M.dataDensity_le_action ht le_rfl s r u ξ
  · intro h
    apply (h.const_mul (M.localUpper t)).mono' (M.actionDensity_meas _ _ _ _)
    filter_upwards with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (M.actionDensity_nonneg _ _ _ _ _)]
    exact M.actionDensity_le_data ht le_rfl s r u ξ

theorem action_iff_data (ht : 0 ≤ t) : M.InAction s 0 t u ↔ InData s u :=
  action_iff_weighted ht

theorem Spectral.iff_data (h : M.Spectral t w u) (ht : 0 ≤ t) : InData s u ↔ InH s 0 w :=
  (action_iff_data ht).symm.trans (h.iff_inAction ht)

theorem action_le_dataNorm (M : Model d) (ht : 0 ≤ t) (hR : t ≤ R) (hu : InData s u) :
    M.action s 0 t u ≤ √(M.localUpper R) * dataNorm s u := by
  have hi : Integrable (dataDensity s 0 u) := inWeightedData_iff.mp hu
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) (dataNorm_nonneg _ _))
  rw [action_sq ((action_iff_data ht).mpr hu),mul_pow,sq_sqrt (M.localUpper_pos R).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sq_le_dataNorm hu) (M.localUpper_pos R).le)
  rw [← integral_const_mul]
  exact integral_mono ((action_iff_data ht).mpr hu) (hi.const_mul _) (M.actionDensity_le_data ht hR _ _ u)

theorem dataNorm_le_action (ht : 0 ≤ t) (hR : t ≤ R) (hu : M.InAction s 0 t u) :
    dataNorm s u ≤ √(2 * M.localLower R) * M.action s 0 t u := by
  have hd := (action_iff_data ht).mp hu
  have ha : 0 ≤ M.action s 0 t u := sqrt_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg (sqrt_nonneg _) ha)
  rw [mul_pow,sq_sqrt (mul_nonneg (by norm_num) (M.localLower_pos R).le),action_sq hu,mul_assoc]
  refine (dataNorm_le_sq hd).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← integral_const_mul]
  unfold InAction at hu
  exact integral_mono (inWeightedData_iff.mp hd) (hu.const_mul _) (M.dataDensity_le_action ht hR _ _ u)

end Model
end FLRW
