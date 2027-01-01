import FLRW.Critical.Rates

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}


structure CriticalEstimates (M : Model d) (s b η : ℝ) where
  P : ℝ
  C : ℝ
  Q : ℝ
  control : M.CriticalControl s P C
  sub : Suborder d s b
  rate : M.Rate s b η
  one : 1 ≤ Q
  rotation : ∀ {t y L : ℝ} {u : CField d}, |t| ≤ y → Bounded u → supNorm u ≤ L → L ≤ 1 →
    InH s 0 u → HBound s 0 (M.R t u) (Q*exp (η*y)*hNorm s 0 u)
  shear : ∀ {t y L : ℝ} {u v : CField d}, |t| ≤ y → Bounded u → supNorm u ≤ L →
    Bounded v → supNorm v ≤ L → L ≤ 1 →
    ‖M.R t u-M.R t v‖ ≤ Q*exp (η*y)*‖u-v‖

theorem critical_estimates (hs : M.Regular s) (hp : M.p = M.pc)
    (hb : Suborder d s b) (he : M.Rate s b η) : Nonempty (M.CriticalEstimates s b η) := by
  obtain ⟨P,C,h⟩ := M.critical_control hs hp
  obtain ⟨A,ha,hA⟩ := cubic_exp_bound he.1
  obtain ⟨B,hb',hB⟩ := M.rotation_log (hs.comp M) 0
  let Q := max 1 (max (B*A) ((1+|M.κ| * M.k)*A))
  have hk := M.k_pos
  refine ⟨P,C,Q,h,hb,he,le_max_left _ _,?_,?_⟩
  · intro t y L u ht h1 h2 hL hu
    have h0 := (supNorm_nonneg _).trans h2
    have h3 := M.rotFactor_exp h0 hL ht hA
    have h4 : B * M.rotFactor t L ≤ Q * exp (η*y) := by
      refine (mul_le_mul_of_nonneg_left h3 hb'.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (exp_pos _).le
    exact (hB _ _ _ h1 h2 hu).mono (mul_le_mul_of_nonneg_right h4 (hNorm_nonneg _ _ _))
  · intro t y L u v ht h1 h2 h3 h4 hL
    have h0 := (supNorm_nonneg _).trans h2
    have h5 := M.rotFactor_exp h0 hL ht hA
    apply (M.R_lipschitz t h1 h2 h3 h4).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine ((M.lip_rotFactor t h0).trans (mul_le_mul_of_nonneg_left h5 (by positivity))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (exp_pos _).le

namespace CriticalEstimates
variable (E : M.CriticalEstimates s b η)

def small (L : ℝ) : Prop := L ≤ 1 ∧ E.P*L^M.k ≤ η ∧ M.lipFactor*L^M.k ≤ η

include E in
lemma regular : M.Regular s := E.control.regular

include E in
lemma regular_b : M.Regular b := E.regular.lower E.sub

lemma Qpos : 0 < E.Q := zero_lt_one.trans_le E.one

include E in
lemma bpos : 0 < b := E.regular_b.pos M

include E in
lemma spos : 0 < s := E.regular.pos M

include E in
lemma pos : 0 < η := E.rate.1

end CriticalEstimates
end FLRW.Model
