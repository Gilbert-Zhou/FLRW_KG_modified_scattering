import FLRW.Composition.Continuity

noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW.Model
open Smoothing FLRW.Dyadic
variable {d : ℕ} {a s r A t : ℝ} {u : CField d} (M : Model d)

def rotFactor (t A : ℝ) := (1 + |t| * A^M.k)^3

lemma rotFactor_pos (t : ℝ) (ha : 0 ≤ A) : 0 < M.rotFactor t A := by
  unfold rotFactor
  positivity

lemma rotFactor_le {T : ℝ} (ha : 0 ≤ A) (ht : |t| ≤ T) :
    M.rotFactor t A ≤ M.rotFactor T A := by
  unfold rotFactor
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ht.trans (le_abs_self _)) (by positivity))) 3

lemma rotFactor_three (t : ℝ) (ha : 0 ≤ A) :
    M.rotFactor t (3*A) ≤ (3^M.k)^3 * M.rotFactor t A := by
  unfold rotFactor
  rw [← mul_pow,mul_rpow (by norm_num : (0:ℝ) ≤ 3) ha]
  apply pow_le_pow_left₀ (by positivity)
  linarith [one_le_rpow (by norm_num : (1:ℝ) ≤ 3) M.k_pos.le]

lemma lip_rotFactor (t : ℝ) (ha : 0 ≤ A) :
    1+|M.κ| * M.k * |t| * A^M.k ≤ (1+|M.κ| * M.k) * M.rotFactor t A := by
  have hk := M.k_pos
  have hn : 0 ≤ |t| * A^M.k := by positivity
  have h1 : 1+|t| * A^M.k ≤ M.rotFactor t A := by
    unfold rotFactor
    exact le_self_pow₀ (by linarith) (by decide)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  linarith [mul_nonneg (abs_nonneg M.κ) hk.le]

lemma rotation_damped (ho : M.CompOrder a) (ha : a ≤ 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t A : ℝ), 0 ≤ A → ∀ u : CField d,
      u ∈ ball d A → Damped a (C*M.rotFactor t A) u (M.R t u) := by
  obtain ⟨Q,hq,hQ⟩ := transfer d (zero_lt_one.trans ho.1).le ha
  obtain ⟨C,hc,hC⟩ := M.rotation_tame ho
  have hp := M.k_pos
  have hq' := zero_lt_one.trans_le hq
  refine ⟨((1+|M.κ| * M.k)+C*Q)*(3^M.k)^3,by positivity,?_⟩
  intro t A hA u hu
  have hb : 0 ≤ 3*A := by positivity
  have hl : DiscLip (phase M.κ M.k t) (3*A) (1+|M.κ| * M.k * |t| * (3*A)^M.k) :=
    fun _ _ hx hy => M.phase_lipschitz t hx hy
  have hh : HighBound d (phase M.κ M.k t) a (3*A) (C*M.rotFactor t (3*A)) := by
    intro w hi he
    obtain ⟨hw,hb'⟩ := bounded_of_ae (u := w) he hb
    exact ⟨M.R t w,M.R_ae _ _,hC _ _ _ hw hb' hi⟩
  refine (hQ _ _ _ _ hA (by positivity) (mul_nonneg hc.le (M.rotFactor_pos t hb).le)
    hl hh u (M.R t u) hu (M.R_ae _ _)).mono ?_
  calc
    _ ≤ ((1+|M.κ| * M.k)+C*Q)*M.rotFactor t (3*A) := by linarith [M.lip_rotFactor t hb]
    _ ≤ _ := by
      rw [mul_assoc ((1+|M.κ| * M.k)+C*Q)]
      exact mul_le_mul_of_nonneg_left (M.rotFactor_three t hA) (by positivity)

theorem rotation_log (hs : M.CompOrder s) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t A : ℝ) (u : CField d), Bounded u → supNorm u ≤ A →
      InH s r u → HBound s r (M.R t u) (C * (1+|t| * A^M.k)^3 * hNorm s r u) := by
  obtain ⟨a,ha,ho,ha'⟩ := hs.higher
  obtain ⟨C,hc,hC⟩ := M.rotation_damped ho ha'
  obtain ⟨P,Q,hb⟩ := bounds d (zero_lt_one.trans hs.1) ha r
  have hp := hb.pos
  have hq := hb.pos'
  refine ⟨√(Q*P)*C,by positivity,?_⟩
  intro t A u hu hA hi
  have h := (supNorm_nonneg _).trans hA
  have h' := hb.transfer hi (mul_nonneg hc.le (M.rotFactor_pos t h).le)
    (hC t A h u (hu.in_ball hA))
  exact h'.mono (le_of_eq (by unfold rotFactor; ring))

end FLRW.Model
