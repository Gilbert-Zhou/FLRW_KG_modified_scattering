import FLRW.LowOrder.Errors

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A B y : ℝ}
  {a : Amplitude d} {W u : CField d}


lemma rotation_polynomial (hs : M.Regular b) (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {δ : ℝ} {W : CField d}, δ ≤ 1 → HBound b 0 W (C*δ) →
      ∀ y ≥ (0:ℝ), HBound b 0 (M.R y W) (A*δ*(1+y)^3) := by
  obtain ⟨D,hd,hD⟩ := M.rotation_tame (hs.comp M)
  let L := embeddingConst d b * C
  have hl : 0 ≤ L := mul_nonneg (embeddingConst_nonneg _ _) hc.le
  refine ⟨D*(1+L^M.k)^3*C,by positivity,?_⟩
  intro δ W hδ hW y hy
  have h1 := hW.sup hs.1
  have h2 : supNorm W ≤ L := h1.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hc.le hδ) (embeddingConst_nonneg _ _))
  apply (hD y _ _ h1.1 h2 hW.1).mono
  have h3 : 1+|y| * L^M.k ≤ (1+L^M.k)*(1+y) := by
    rw [abs_of_nonneg hy]
    linarith [rpow_nonneg hl M.k]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 3)
    hd.le) hW.2 (hNorm_nonneg _ _ _) (by positivity)).trans_eq ?_
  ring

structure LowPolynomial (M : Model d) (b A δ : ℝ) (a : Amplitude d) (W : CField d) : Prop where
  terminal : HBound b 0 W (A*δ)
  rotated : ∀ y ≥ (0:ℝ), HBound b 0 (M.R y W) (A*δ*(1+y)^3)
  amplitude : ∀ y ≥ (0:ℝ), HBound b 0 (a y) (A*δ*(1+y)^3)
  displacement : ∀ y ≥ (0:ℝ), HBound b 0 (complexify (M.disp y (a y))) (A*δ*(1+y)^3)

namespace CriticalEstimates

theorem polynomial (E : M.CriticalEstimates s b η) :
    ∃ A : ℝ, 0 < A ∧ ∀ {K δ : ℝ} {a : Amplitude d} {W : CField d},
      1 ≤ K → 0 ≤ δ → K*δ ≤ 1 → E.Ends K δ a W → M.LowPolynomial b A δ a W := by
  obtain ⟨B,hb,hB⟩ := rotation_polynomial E.regular_b E.end_pos
  let C := E.endCost+B
  let A := C+√M.energyBound*C
  have hp := E.end_pos
  have hc : 0 < C := by unfold C; positivity
  have hA : C ≤ A := le_add_of_nonneg_right (by positivity)
  have hE : E.endCost ≤ A := (le_add_of_nonneg_right hb.le).trans hA
  have hB' : B ≤ A := (le_add_of_nonneg_left hp.le).trans hA
  refine ⟨A,hc.trans_le hA,?_⟩
  intro K δ a W hk hd hu h
  have hr := hB ((le_mul_of_one_le_left hd hk).trans hu) h.final
  have h1 (y : ℝ) (hy : 0 ≤ y) : HBound b 0 (a y) (C*δ*(1+y)^3) := by
    have hx := (h.low_error hk hd hu hy).add (hr y hy)
    rw [sub_add_cancel] at hx
    apply hx.mono
    unfold C
    rw [add_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr E.rate.margin_pos.le)
        hy)).trans (one_le_pow₀ (le_add_of_nonneg_right hy))) (by positivity)) le_rfl
  refine ⟨h.final.mono (mul_le_mul_of_nonneg_right hE hd),?_,?_,?_⟩
  · exact fun y hy => (hr y hy).mono (by gcongr)
  · exact fun y hy => (h1 y hy).mono (by gcongr)
  intro y hy
  apply (M.disp_bound (E.regular_b.half M) hy (h1 y hy).1).mono
  refine (mul_le_mul_of_nonneg_left (h1 y hy).2 (sqrt_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hc.le) hd) (by positivity)

end CriticalEstimates
end FLRW.Model
