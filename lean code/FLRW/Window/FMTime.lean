import FLRW.Window.Integrand

noncomputable section
open Real Filter Topology Set MeasureTheory
open scoped ComplexConjugate
namespace FLRW
variable {d : ℕ} {C D H : ℝ} {f g : Space d → ℂ} {u v : CField d}

variable {h : Space d → ℂ} {B a : ℝ}

theorem fm_slope (hf : MultBound f C) (hg : MultBound g D) (hh : MultBound h H)
    (hb : 0 ≤ B) (he : ∀ ξ, ‖f ξ-g ξ-a • h ξ‖ ≤ B) :
    ‖fm f - fm g - a • fm h‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro v
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
  rw [← FT.norm_map (fm f v - _ - _),← FT.norm_map v,map_sub,map_sub,FT_real_smul]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf.fm_ae v,hg.fm_ae v,hh.fm_ae v,
    Lp.coeFn_sub (FT (fm f v)) (FT (fm g v)),Lp.coeFn_smul a (FT (fm h v)),
    Lp.coeFn_sub (FT (fm f v)-FT (fm g v)) (a • FT (fm h v))]
    with ξ hf' hg' hh' h1 h2 h3
  simp only [h3,h2,h1,Pi.sub_apply,Pi.smul_apply,hf',hg',hh']
  rw [← sub_mul,← smul_mul_assoc,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (he ξ) (norm_nonneg _)

/-- Lifting a first derivative through the multiplier on a compact range.
The static factor may carry an arbitrary continuous initial phase. -/
theorem fm_deriv {F G : ℝ → ℝ → ℂ} {f g : ℝ → Space d → ℂ} {q : Space d → ℝ}
    {K : Set ℝ} {t : ℝ} (hk : IsCompact K) (hq : ∀ ξ, q ξ ∈ K)
    (hg : Continuous (Function.uncurry G)) (hd : ∀ r z, HasDerivAt (fun x => F x z) (G r z) r)
    (hf : ∀ x, ∃ C, MultBound (f x) C) (hb : ∃ C, MultBound (g t) C)
    (hp : ∀ x ξ, f x ξ = h ξ * F x (q ξ))
    (hr : ∀ ξ, g t ξ = h ξ * G t (q ξ)) (hh : ∀ ξ, ‖h ξ‖ = 1) :
    HasDerivAt (fun y => fm (f y)) (fm (g t)) t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [uniform_deriv hk t hg hd he] with y hy
  obtain ⟨C,hC⟩ := hf y
  obtain ⟨D,hD⟩ := hf t
  obtain ⟨B,hB⟩ := hb
  apply fm_slope hC hD hB (by positivity)
  intro ξ
  rw [hp,hp,hr,← mul_sub,← mul_smul_comm,← mul_sub,norm_mul,hh,one_mul]
  exact hy _ (hq ξ)

end FLRW
