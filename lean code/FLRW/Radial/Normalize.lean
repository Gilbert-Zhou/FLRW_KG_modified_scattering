import FLRW.Radial.Triple
import FLRW.Flow.PhaseBounds

/-! Normalize the base point and retain the small factor in the phase. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E}
  {k γ A C : ℝ} {w v h : ℂ}

def Homogeneous (k : ℝ) (F : ℂ → E) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ z, F (A • z) = A^k • F z

def unitAt (A : ℝ) (w : ℂ) := A⁻¹ • w

lemma unit_norm (ha : 0 < A) (w : ℂ) : ‖unitAt A w‖ = ‖w‖ / A := by
  rw [unitAt,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),div_eq_inv_mul]

lemma unit_base (hw : 0 < ‖w‖) : ‖unitAt ‖w‖ w‖ = 1 := by
  rw [unit_norm hw,div_self hw.ne']

lemma unit_cancel (ha : 0 < A) (z : ℂ) : A • unitAt A z = z :=
  smul_inv_smul₀ ha.ne' z

lemma unit_sub (ha : 0 < A) (v w : ℂ) :
    ‖unitAt A v - unitAt A w‖ = ‖v-w‖ / A := by
  unfold unitAt
  rw [← smul_sub]
  exact unit_norm ha _

lemma Homogeneous.annular (hh : Homogeneous k F) (hs : SmoothAway F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w v : ℂ, 0 < ‖w‖ → ‖v-w‖ ≤ ‖w‖/2 →
      ‖F v - F w‖ ≤ C * ‖w‖^k * (‖v-w‖/‖w‖) := by
  obtain ⟨K,hk,hK⟩ := hs.lipschitz
  refine ⟨K,hk,?_⟩
  intro w v hw hd
  have he := hK _ (unitAt ‖w‖ v) (unit_base hw)
    (by rw [unit_sub hw,div_le_iff₀ hw]; linarith)
  rw [unit_sub hw] at he
  have hc (z : ℂ) : F z = ‖w‖^k • F (unitAt ‖w‖ z) :=
    (congrArg F (unit_cancel hw z).symm).trans (hh _ hw _)
  calc
    _ = ‖w‖^k * ‖F (unitAt ‖w‖ v)-F (unitAt ‖w‖ w)‖ := by
      conv_lhs => rw [hc v,hc w,← smul_sub,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    _ ≤ ‖w‖^k * (K * (‖v-w‖/‖w‖)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

lemma radius_hom (k : ℝ) : Homogeneous k (fun z : ℂ => ‖z‖^k) := by
  intro A ha z
  dsimp only
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_rpow ha.le (norm_nonneg _),smul_eq_mul]

lemma shear_hom {d : ℕ} (M : Model d) : Homogeneous M.k M.shear := by
  intro A ha z
  apply ContinuousLinearMap.ext
  intro x
  rw [M.shear_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_rpow ha.le (norm_nonneg _),
    real_inner_smul_left,smul_apply,M.shear_apply,smul_smul,smul_smul]
  congr 1
  have he : A ^ (M.k-2) * A ^ 2 = A ^ M.k := by
    rw [← Real.rpow_two,← rpow_add ha,sub_add_cancel]
  linear_combination M.k * ‖z‖^(M.k-2) * inner ℝ z x * he

end FLRW.Radial
