import FLRW.LongRange.PowerComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! Estimates at infinity. Data are not required to satisfy any bounds at
negative times. -/
noncomputable section
open Filter Topology Set Real
namespace FLRW
variable {E : Type*} [NormedAddCommGroup E] {u v : ℝ → E}
  {f g : ℝ → ℝ} {a b c : ℝ}

def LateBound (u : ℝ → E) : Prop := ∃ C : ℝ, ∀ᶠ t in atTop, ‖u t‖ ≤ C

theorem LateBound.of_le {C : ℝ} (h : ∀ t, ‖u t‖ ≤ C) : LateBound u :=
  ⟨C,Eventually.of_forall h⟩

theorem LateBound.of_zero (h : Tendsto u atTop (𝓝 0)) : LateBound u := by
  have hn := h.norm
  rw [norm_zero] at hn
  exact ⟨1, (hn.eventually (gt_mem_nhds zero_lt_one)).mono fun _ ht => le_of_lt ht⟩

theorem LateBound.add (hu : LateBound u) (hv : LateBound v) :
    LateBound (fun t => u t + v t) := by
  obtain ⟨C,hC⟩ := hu
  obtain ⟨D,hD⟩ := hv
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with t h₁ h₂
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem LateBound.neg (hu : LateBound u) : LateBound (fun t => -u t) := by
  obtain ⟨C,hC⟩ := hu
  exact ⟨C,by simpa only [norm_neg] using hC⟩

theorem LateBound.sub (hu : LateBound u) (hv : LateBound v) :
    LateBound (fun t => u t - v t) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem LateBound.mul (hf : LateBound f) (hg : LateBound g) :
    LateBound (fun t => f t * g t) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C*D,?_⟩
  filter_upwards [hC,hD] with t h₁ h₂
  exact (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))

theorem LateBound.zero_mul (hg : LateBound g) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t => f t * g t) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hg
  exact hf.zero_mul_isBoundedUnder_le ⟨C,eventually_map.mpr hC⟩

theorem LateBound.mul_zero (hf : LateBound f) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t => f t * g t) atTop (𝓝 0) := by
  simpa only [mul_comm] using hf.zero_mul hg

theorem LateBound.no_log (hf : LateBound f) (hc : 0 < c)
    (hd : ∀ᶠ t in atTop, HasDerivAt f (g t) t ∧ c * (T t)⁻¹ ≤ g t) :
    False := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨x,hx⟩ := eventually_atTop.mp (hd.and (eventually_ge_atTop (0:ℝ)))
  let F := fun t => f t - c * ell t
  have dF (t : ℝ) (ht : t ∈ Ici x) : HasDerivAt F (g t - c * (T t)⁻¹) t :=
    (hx t ht).1.1.sub ((hasDerivAt_ell (hx t ht).2).const_mul _)
  have hm : MonotoneOn F (Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (dF t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dF t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(dF t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (hx t (interior_subset ht)).1.2
  have htop := (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_ell
  obtain ⟨t,⟨ht,hb⟩,hl⟩ := (((eventually_ge_atTop x).and hC).and
    (htop.eventually (eventually_gt_atTop (C - F x)))).exists
  have he : F x ≤ f t - c * ell t := hm (mem_Ici.mpr (le_refl x)) (mem_Ici.mpr ht) ht
  rw [Real.norm_eq_abs] at hb
  change C - F x < c * ell t at hl
  linarith [le_abs_self (f t)]

end FLRW
