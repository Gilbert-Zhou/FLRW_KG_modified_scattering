import FLRW.Flow.ZeroSolution
import FLRW.Flow.PhysicalPeak
import FLRW.Flow.Profiles

/-! Consequences of (3.5), in the exact reverse uniqueness class. -/
noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b η C δ γ L : ℝ} {u : Path d}
  {a : Amplitude d} {W : CField d}

theorem Rate.half (hr : M.Rate s b η) (hb : Suborder d s b) :
    0 < M.ρ s 0 / 2 ∧ M.ρ s 0 / 2 ≤ M.ρ s 0 - 3*η := by
  have h0 : 0 ≤ b := by linarith [hb.1,M.d_pos]
  have h := M.ρ_anti (h0.trans_lt hb.2) h0
  constructor <;> linarith [hr.1,hr.2]

theorem PairBounds.decay (h : M.PairBounds s b η C δ u a W)
    (hb : Suborder d s b) (hγ : γ ≤ M.ρ s 0 - 3*η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in atTop, ‖a y - M.R y W‖ ≤ K * exp (-γ*y) := by
  let A := C * δ ^ (1 + M.k * (1-(0:ℝ)/s))
  have h0 : 0 ≤ b := by linarith [hb.1,M.d_pos]
  refine ⟨|A|+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  have he := ((h.2.2 y hy).2.2.2 0 ⟨le_rfl,h0⟩).2
  rw [hNorm_basic] at he
  exact he.trans (mul_le_mul ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγ) hy))
    (exp_pos _).le (by positivity))

theorem PairBounds.profile (h : M.PairBounds s b η C δ u a W)
    (hb : Suborder d s b) (hr : M.Rate s b η) : M.Aprofile a W := by
  obtain ⟨K,_,hK⟩ := h.decay hb (hr.half hb).2
  have h0 := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr (hr.half hb).1)).mpr tendsto_id)
  have ht := h0.const_mul K
  rw [mul_zero] at ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hK ht)

/-- Only this application to a constructed orbit needs a rate obtained
from the error estimate (3.5). -/
theorem PairBounds.backwardClass {c : ℝ} (h : M.PairBounds s b η C δ u a W)
    (hb : Suborder d s b) (hγ : γ ≤ M.ρ s 0 - 3*η)
    (hc : 1/2 ≤ c) (ho : M.Orbit c u a) (hL : C*δ ≤ L) :
    M.BackwardClass γ L W u a := by
  refine ⟨ho.1.energy hc,ho.2.2.2.2.1,?_,h.decay hb hγ⟩
  intro t ht
  obtain ⟨_,hv,hu,_⟩ := h.2.2 (ell t) (ell_nonneg ht)
  rw [time_ell ht] at hv hu
  exact ⟨hv,by linarith [hNorm_nonneg b 0 (a 0),hNorm_nonneg b 0 W,supNorm_nonneg (a (ell t))]⟩

end FLRW.Model
