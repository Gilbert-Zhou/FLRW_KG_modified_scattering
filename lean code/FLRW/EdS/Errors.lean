import FLRW.Flow.PhysicalBounds
import FLRW.EdSParameters

/-! Extraction of the two error norms in (1.3). The unit modulus
factor is used only in L². -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW.Model
variable {M : Model 3} {C δ : ℝ} {u : Path 3} {W : CField 3}

theorem eds_compensate (hk : M.k = 1) (hκ : M.κ = edsKappa M.m M.lam)
    (y : ℝ) (Z W : CField 3) :
    ∃ E : CField 3, (∀ᵐ x ∂volume,
      E x = Z x * Complex.exp (↑(edsKappa M.m M.lam * ‖W x‖ * y) * Complex.I) - W x) ∧
      ‖E‖ ≤ ‖Z - M.R y W‖ := by
  let F := fun x => Z x * phasor (M.κ * ‖W x‖ * y) - W x
  have he : ∀ᵐ x ∂volume, ‖F x‖ ≤ ‖(Z - M.R y W) x‖ := by
    filter_upwards [Lp.coeFn_sub Z (M.R y W),M.R_ae y W] with x hx hw
    have hp : phase M.κ M.k y (W x) * phasor (M.κ * ‖W x‖ * y) = W x := by
      change W x * phasor (-M.κ * y * ‖W x‖ ^ M.k) * _ = _
      rw [mul_assoc,← phasor_add,hk,Real.rpow_one,
        show -M.κ * y * ‖W x‖ + M.κ * ‖W x‖ * y = 0 by ring]
      simp [phasor]
    have hh : F x = (Z - M.R y W) x * phasor (M.κ * ‖W x‖ * y) := by
      rw [hx,Pi.sub_apply,hw,sub_mul,hp]
    rw [hh,norm_mul,phasor_norm,mul_one]
  have hm : MemLp F 2 volume := by
    refine (Lp.memLp _).of_le ?_ he
    exact ((Lp.aestronglyMeasurable Z).mul (phasor_cont.comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable W).norm).mul
        aestronglyMeasurable_const))).sub (Lp.aestronglyMeasurable W)
  refine ⟨hm.toLp F,?_,Lp.norm_le_norm_of_ae_le ?_⟩
  · rw [← hκ]
    exact hm.coeFn_toLp
  filter_upwards [hm.coeFn_toLp,he] with x hx hy
  rw [hx]
  exact hy

theorem PhysicalBounds.edsErrors (h : M.PhysicalBounds (9/4) 2 (1/400) C δ u W)
    (hk : M.k = 1) (hκ : M.κ = edsKappa M.m M.lam)
    (hr : 1/4 < M.ρ (9/4) 0 - 3*(1/400))
    (hr' : 1/16 < M.ρ (9/4) (13/8) - 3*(1/400)) :
    M.EdSErrors C δ u W := by
  have hw := (h.2 0 le_rfl).2.1
  have hl : hNorm 2 0 W ≤ C * δ := by linarith [supNorm_nonneg (M.v u 0).1]
  have hd : 0 ≤ C * δ := (hNorm_nonneg _ _ _).trans hl
  refine ⟨⟨h.1,hl⟩,?_⟩
  intro t ht
  obtain ⟨_,_,hh⟩ := h.2 t ht
  constructor
  · obtain ⟨E,hE,hb⟩ := eds_compensate hk hκ (ell t) (M.Z t (M.v u t)) W
    have h0 := ((hh 0 ⟨le_rfl,by norm_num⟩).2 (by norm_num)).2
    rw [hNorm_basic] at h0
    exact ⟨E,hE,hb.trans (h0.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (one_le_T ht) (by linarith)) hd))⟩
  exact ((hh (13/8) ⟨by norm_num,by norm_num⟩).2 (by norm_num)).mono
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (one_le_T ht)
      (by linarith)) hd)

end FLRW.Model
