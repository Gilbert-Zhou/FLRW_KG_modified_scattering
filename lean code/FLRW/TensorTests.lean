import FLRW.WeakTools
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Tensor testing and separation of spatial L² classes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace FLRW
variable {d : ℕ}

def tensorTest (φ : ℝ → ℝ) (ψ : Space d → ℝ) (z : ST d) : ℝ :=
  φ z.1 * ψ z.2

theorem test_tensor {φ : ℝ → ℝ} {ψ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) : Test (tensorTest φ ψ) := by
  have hK : IsCompact (tsupport φ ×ˢ tsupport ψ) := IsCompact.prod hcφ hcψ
  have hsub : Function.support (tensorTest φ ψ) ⊆ tsupport φ ×ˢ tsupport ψ := by
    intro z hz
    change φ z.1 * ψ z.2 ≠ 0 at hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩
  have hcl := closure_minimal hsub hK.isClosed
  exact ⟨(hφ.comp contDiff_fst).mul (hψ.comp contDiff_snd),
    HasCompactSupport.of_support_subset_isCompact hK hsub, fun _ hz => hs (hcl hz).1⟩

theorem dt_tensor {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (ψ : Space d → ℝ) (z : ST d) :
    dtTest (tensorTest φ ψ) z = deriv φ z.1 * ψ z.2 :=
  (((hφ.differentiable (by simp)) z.1).hasDerivAt.mul_const (ψ z.2)).deriv

theorem lap_tensor (φ : ℝ → ℝ) (ψ : Space d → ℝ) (z : ST d) :
    lapTest (tensorTest φ ψ) z = φ z.1 * laplacian ψ z.2 := by
  simp only [lapTest, tensorTest, laplacian, partialR_const_mul, Finset.mul_sum]

theorem integral_future (F : ST d → ℝ) (h : IntegrableOn F (future d) volume) :
    (∫ z in future d, F z) = ∫ t in Ioi (0:ℝ), ∫ x, F (t,x) := by
  have he : future d = Ioi (0:ℝ) ×ˢ (univ : Set (Space d)) := by
    ext z
    simp [future]
  rw [he, Measure.volume_eq_prod] at h ⊢
  rw [setIntegral_prod F h]
  simp

theorem spatial_inner {ψ : Space d → ℝ} (hψ : MemLp ψ 2 volume) (u : RField d) :
    inner ℝ (hψ.toLp ψ) u = ∫ x, ψ x * u x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hψ.coeFn_toLp] with x hx
  simp [hx, RCLike.inner_apply, mul_comm]

theorem field_eq_zero_of_tests {u : RField d}
    (h : ∀ ψ : Space d → ℝ, ∀ hψ : ContDiff ℝ ∞ ψ, ∀ hc : HasCompactSupport ψ,
      let hmem : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hc
      inner ℝ (hmem.toLp ψ) u = 0) : u = 0 := by
  have hu := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp u).locallyIntegrable (by norm_num)) (fun ψ hψ hc => by
      have hx := h ψ hψ hc
      dsimp only at hx
      rw [spatial_inner] at hx
      exact hx)
  apply Lp.ext
  filter_upwards [hu] with x hx
  simp [hx]

/-- The first spacetime identity integrated in space. -/
theorem integrated_velocity {u : Path d} {c D V : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hu : WeakSystem c D V F u) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    {ψ : Space d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hm : MemLp ψ 2 volume) :
    (∫ t in Ioi (0:ℝ), inner ℝ (hm.toLp ψ)
      (deriv φ t • (u t).1 + φ t • (u t).2)) = 0 := by
  obtain ⟨U,G,hU,hG,_,h⟩ := hu
  have hrow := (h _ (test_tensor hφ hcφ hs hψ hcψ)).1
  refine Eq.trans ?_ hrow.2
  rw [integral_future _ hrow.1]
  apply integral_congr_ae
  filter_upwards [hU.2.2,hG.2.2] with t hUt hGt
  rw [spatial_inner]
  apply integral_congr_ae
  filter_upwards [hUt,hGt,Lp.coeFn_smul (deriv φ t) (u t).1,
    Lp.coeFn_smul (φ t) (u t).2,Lp.coeFn_add (deriv φ t • (u t).1) (φ t • (u t).2)]
    with x hx hy h₁ h₂ h₃
  simp only [h₃, Pi.add_apply, h₁, h₂, Pi.smul_apply, smul_eq_mul, dt_tensor hφ, tensorTest,
    hx, hy]
  ring

end FLRW
