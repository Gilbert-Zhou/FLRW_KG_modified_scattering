import FLRW.EdS.Component
import FLRW.EdS.Errors

/-! Passage from coordinate estimates to the logarithmic growth of ∇Z. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW

theorem gradNorm_limit {d : ℕ} {H : ℝ → Fin d → CField d} {A : Fin d → CField d}
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, Tendsto (fun t => ‖H t i‖ / ell t) atTop (𝓝 (B * ‖A i‖))) :
    Tendsto (fun t => gradNorm (H t) / ell t) atTop (𝓝 (B * gradNorm A)) := by
  have hs : Tendsto (fun t => ∑ i, (‖H t i‖ / ell t)^2)
      atTop (𝓝 (∑ i, (B * ‖A i‖)^2)) :=
    tendsto_finsetSum _ fun i _ => (h i).pow 2
  have ha := hs.sqrt
  have he : √(∑ i, (B * ‖A i‖)^2) = B * gradNorm A := by
    simp only [mul_pow,← Finset.mul_sum]
    rw [sqrt_mul (sq_nonneg _),sqrt_sq hb]
    rfl
  rw [he] at ha
  refine ha.congr' ?_
  filter_upwards [tendsto_ell.eventually (eventually_ge_atTop (0:ℝ))] with t ht
  simp only [div_pow,← Finset.sum_div]
  rw [sqrt_div (by positivity),sqrt_sq ht]
  rfl

namespace Model
variable {M : Model 3} {W : CField 3} {u : Path 3} {C δ : ℝ}
    {G A U : Fin 3 → CField 3}

theorem EdSErrors.step (h : M.EdSErrors C δ u W) (hk : M.k = 1)
    (hu : WeakGradient W U) (hg : WeakGradient (modulus W) G)
    (ha : ∀ i, ∀ᵐ x ∂volume, A i x = (‖W x‖:ℂ) * G i x)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ H, WeakGradient (M.Z t (M.v u t)) H ∧
      ∀ i, |‖H i‖ - |M.κ| * ‖A i‖ * ell t| ≤ C * δ + ‖U i‖ := by
  have hw := h.1.1.rep (by norm_num)
  have hb := (h.1.1.bounded (by norm_num)).1
  obtain ⟨V,hv,hv'⟩ := M.R_gradient hk hw hb hu hg (ell t)
  have he := (h.2 t ht).2
  have he' : HBound (13/8) 0 (M.Z t (M.v u t) - M.R (ell t) W) (C*δ) :=
    he.mono (mul_le_of_le_one_right h.1.nonneg
      (rpow_le_one_of_one_le_of_nonpos (one_le_T ht) (by norm_num)))
  have hd := gradient_spec (he'.1.mono (b := 1) (by norm_num) le_rfl)
  let D := gradient (he'.1.mono (b := 1) (by norm_num) le_rfl)
  refine ⟨fun i => D i + V i,?_,?_⟩
  · simpa only [sub_add_cancel] using hd.add hv
  intro i
  have h₁ : |‖D i + V i‖ - ‖V i‖| ≤ C*δ := by
    have h' : ‖D i‖ ≤ C*δ := hd.component (by norm_num) he' i
    exact (abs_norm_sub_norm_le _ _).trans (by rw [add_sub_cancel_right]; exact h')
  have h₂ := rotated_component hw hb (-M.κ*ell t) ha hv' i
  rw [abs_mul,abs_neg,abs_of_nonneg (ell_nonneg ht),mul_right_comm |M.κ|] at h₂
  exact (abs_sub_le _ ‖V i‖ _).trans (add_le_add h₁ h₂)

theorem EdSErrors.gradient (h : M.EdSErrors C δ u W) (hk : M.k = 1)
    (hκ : M.κ = edsKappa M.m M.lam) (hne : W ≠ 0) : M.EdSGradient u W := by
  have hu := gradient_spec (h.1.1.mono (b := 1) (by norm_num) le_rfl)
  have hg := gradient_spec hu.inH.modulus_H1
  obtain ⟨A,ha,ha'⟩ := weighted_gradient_pos (h.1.1.rep (by norm_num))
    (h.1.1.bounded (by norm_num)).1 hg hne
  choose! H hH hH' using h.step hk hu hg ha
  refine ⟨modulus W,modulus_ae W,_,hg,lengthField A,lengthField_mul ha,H,hH,?_⟩
  rw [← hκ,lengthField_norm]
  refine ⟨mul_pos (abs_pos.mpr M.κ_ne_zero) ha',gradNorm_limit (abs_nonneg _) ?_⟩
  intro i
  apply component_limit (C := C * δ + ‖FLRW.gradient hu.inH i‖)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact hH' t ht i

end Model
end FLRW
