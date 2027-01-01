import FLRW.Critical.ForwardLimit
import FLRW.Flow.Exclusion

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s P C L l t x y A b r η : ℝ} {a : Amplitude d} {I : Set ℝ}

variable (E : M.CriticalEstimates s b η) {u v W : CField d} {D δ K z ε : ℝ}
namespace CriticalEstimates

structure Sizing (K ε : ℝ) : Prop where
  one : 1 ≤ K
  pos : 0 < ε
  small : E.small (K*ε)
  embed : embeddingConst d b ≤ K
  forward : E.fwdPeak < K

theorem sizing (A : ℝ) : ∃ K ε, E.Sizing K ε ∧ A < K := by
  let K := 1 + max 1 (max (embeddingConst d b) (max E.fwdPeak A))
  have hK : 1 ≤ K := by
    unfold K
    linarith [le_max_left (1:ℝ) (max (embeddingConst d b) (max E.fwdPeak A))]
  have h1 : max (embeddingConst d b) (max E.fwdPeak A) < K := by
    unfold K
    linarith [le_max_right (1:ℝ) (max (embeddingConst d b) (max E.fwdPeak A))]
  have h2 := (le_max_right _ _).trans_lt h1
  have hk := zero_lt_one.trans_le hK
  let F := fun t : ℝ => max E.P M.lipFactor * (K*t)^M.k
  have hc : Continuous F := continuous_const.mul
    ((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr M.k_pos.le))
  obtain ⟨ε,he,hε⟩ := exists_small_pos hc.continuousAt (c := η)
    (by unfold F; rw [mul_zero,zero_rpow M.k_pos.ne',mul_zero]; exact E.pos)
  have hp : 0 ≤ (K*ε)^M.k := by positivity
  have hf := (mul_le_mul_of_nonneg_right (le_max_left E.P M.lipFactor) hp).trans hε.le
  have hg := (mul_le_mul_of_nonneg_right (le_max_right E.P M.lipFactor) hp).trans hε.le
  let ε' := min ε K⁻¹
  have he' : 0 < ε' := lt_min he (inv_pos.mpr hk)
  have h3 := Real.rpow_le_rpow (mul_pos hk he').le
    (mul_le_mul_of_nonneg_left (min_le_left ε K⁻¹) hk.le) M.k_pos.le
  refine ⟨K,ε',⟨hK,he',⟨?_,(mul_le_mul_of_nonneg_left h3 E.control.Ppos.le).trans hf,
    (mul_le_mul_of_nonneg_left h3 M.lipFactor_pos.le).trans hg⟩,
    (le_max_left _ _).trans h1.le,(le_max_left _ _).trans_lt h2⟩,(le_max_right _ _).trans_lt h2⟩
  exact (mul_le_mul_of_nonneg_left (min_le_right ε K⁻¹) hk.le).trans_eq (mul_inv_cancel₀ hk.ne')

variable {E}

lemma Sizing.Kpos (h : E.Sizing K ε) : 0 < K := zero_lt_one.trans_le h.one

lemma Sizing.atSize (h : E.Sizing K ε) (hδ : δ ∈ Icc 0 ε) : E.small (K*δ) :=
  h.small.mono (mul_nonneg h.Kpos.le hδ.1) (mul_le_mul_of_nonneg_left hδ.2 h.Kpos.le)

lemma Sizing.initial (h : E.Sizing K ε) (hδ : δ ≤ ε) (hu : HBound s 0 u δ) :
    Bounded u ∧ supNorm u ≤ K*δ ∧ K*δ ≤ 1 := by
  have hi := ((hu.1.weaken E.sub.2.le le_rfl).mono hu.2).sup E.sub.1
  exact ⟨hi.1,hi.2.trans (mul_le_mul_of_nonneg_right h.embed hu.nonneg),
    (h.atSize ⟨hu.nonneg,hδ⟩).1⟩

theorem Sizing.outgoing (h : E.Sizing K ε) (hδ : δ ≤ ε) (hu : HBound s 0 u δ) :
    ∃ a W, E.Outgoing (K*δ) δ a W ∧ a 0 = u := by
  have h1 := (mul_le_mul_of_nonneg_left hδ E.fwdPeak_nonneg).trans_lt
    (mul_lt_mul_of_pos_right h.forward h.pos)
  obtain ⟨a,ha,hi⟩ := forward_global h.small h1 hu
  have h2 := ha.sharpen (mul_le_mul_of_nonneg_right h.forward.le hu.nonneg)
    (mul_le_mul_of_nonneg_left hδ h.Kpos.le)
  obtain ⟨W,hw⟩ := h2.limit
  exact ⟨a,W,hw,hi⟩

end CriticalEstimates
end FLRW.Model
