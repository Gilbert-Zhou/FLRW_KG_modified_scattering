import FLRW.Weak.Segment

/-! Time derivatives of fixed spatial observations on a closed segment. -/
noncomputable section
open Set Filter Topology MeasureTheory
open PDE.Analysis.Evolution
open scoped ContDiff
namespace FLRW
variable {d : ℕ} {l b : ℝ} {u : Path d} {f : ℝ → RField d} {M : Model d}

def TimeTestZero (l b : ℝ) (U G : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo l b →
    (∫ t in l..b, deriv φ t * U t + φ t * G t) = 0

theorem TimeTestZero.primitive {U G : ℝ → ℝ} (h : TimeTestZero l b U G)
    (hb : l ≤ b) (hc : ContinuousOn U (Icc l b)) (hi : LocallyIntegrableOn G (Icc l b) volume) :
    PrimitiveOn (Icc l b) U G := by
  refine ⟨hc,fun _ _ hx hy => local_interval ordConnected_Icc hi hx hy,?_⟩
  intro x y hx hy
  rcases hb.eq_or_lt with he | hlt
  · subst b
    have hxy : x = y := (le_antisymm hx.2 hx.1).trans (le_antisymm hy.2 hy.1).symm
    simp [hxy]
  have hU := (hc.mono Ioo_subset_Icc_self).locallyIntegrableOn (μ := volume) measurableSet_Ioo
  have hG := hi.mono_set Ioo_subset_Icc_self
  have hd : HasWeakTimeDerivativeOn (Ioo l b) U G := by
    apply HasWeakTimeDerivativeOn.of_integral_smul_eq hU hG
    intro φ hφ hk hs
    have h1 := HasWeakTimeDerivativeOn.integrable_smul_test hU
      (contDiff_infty_iff_deriv.mp hφ).2.continuous hk.deriv (tsupport_deriv_subset.trans hs)
    have h2 := HasWeakTimeDerivativeOn.integrable_smul_test hG hφ.continuous hk hs
    rw [eq_neg_iff_add_eq_zero,← integral_add h1.integrableOn h2.integrableOn,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb]
    exact h φ hφ hk hs
  exact hd.integral_eq_sub_of_continuousOn hlt hc
    ((hi.integrableOn_compact_subset (Subset.refl _) isCompact_Icc).mono_set Ioo_subset_Icc_self)
    hx hy

theorem Model.SegmentWeak.tensor (h : M.SegmentWeak l b u f) (hl : 0 ≤ l)
    {ψ : Space d → ℝ} (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hp : MemLp ψ 2 volume) (hq : MemLp (laplacian ψ) 2 volume) :
    TimeTestZero l b (fun t => inner ℝ (hp.toLp ψ) (u t).1)
      (fun t => inner ℝ (hp.toLp ψ) (u t).2) ∧
    TimeTestZero l b (fun t => inner ℝ (hp.toLp ψ) (u t).2)
      (fun t => inner ℝ (hq.toLp _) (M.speedSq t • (u t).1) +
        inner ℝ (hp.toLp ψ) (f t - M.potential t • (u t).1)) := by
  have hs : Ioo l b ⊆ Ioi 0 := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hl)
  constructor <;> intro φ hφ hφk hφs
  · let H := test_tensor hφ hφk (hφs.trans hs) hc hk
    obtain ⟨he,_⟩ := h _ H (test_tensor_time hφs)
    refine Eq.trans (intervalIntegral.integral_congr ?_) he
    intro t _
    obtain ⟨h1,h2,_⟩ := tensor_slice H hφ hp hq t
    simp only [h1,h2,real_inner_smul_left]
  · let H := test_tensor hφ hφk (hφs.trans hs) hc hk
    obtain ⟨_,he⟩ := h _ H (test_tensor_time hφs)
    refine Eq.trans (intervalIntegral.integral_congr ?_) he
    intro t _
    obtain ⟨h1,h2,h3⟩ := tensor_slice H hφ hp hq t
    simp only [h1,h2,h3,real_inner_smul_left,mul_add,add_assoc]

end FLRW
