import FLRW.Analysis.LowPass

/-! Dominated convergence for L² representatives depending on a parameter.
The null set used in identifying a representative may depend on the parameter. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {X : Type*} {l : Filter X} [l.IsCountablyGenerated]

theorem tendsto_zero_dom {u : X → CField d} {f : X → Space d → ℂ} {g : Space d → ℝ}
    (he : ∀ᶠ a in l, f a =ᵐ[volume] u a)
    (hg : MemLp g 2 volume) (hb : ∀ᶠ a in l, ∀ᵐ x ∂volume, ‖f a x‖ ≤ g x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun a => f a x) l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hh : Tendsto (fun a => ∫ x, ‖f a x‖^2) l (𝓝 (∫ _ : Space d, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖^2) ?_ ?_ hi ?_
    · filter_upwards [he] with a ha
      exact (((Lp.aestronglyMeasurable (u a)).congr ha.symm).norm.pow 2)
    · filter_upwards [hb] with a ha
      filter_upwards [ha] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_abs_self _)) _
    filter_upwards [ht] with x hx
    simpa using hx.norm.pow 2
  rw [integral_zero] at hh
  have hs := hh.sqrt
  rw [sqrt_zero] at hs
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hs.congr' ?_)
  filter_upwards [he] with a ha
  rw [integral_congr_ae (show (fun x => ‖f a x‖^2) =ᵐ[volume]
    fun x => ‖u a x‖^2 from ha.mono fun x hx => by simp only [hx]),
    ← lp_two_sq,sqrt_sq (norm_nonneg _)]

theorem tendsto_dom {u : X → CField d} {v : CField d} {f : X → Space d → ℂ}
    {g : Space d → ℝ} (he : ∀ᶠ a in l, f a =ᵐ[volume] u a)
    (hg : MemLp g 2 volume) (hb : ∀ᶠ a in l, ∀ᵐ x ∂volume, ‖f a x‖ ≤ g x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun a => f a x) l (𝓝 (v x))) :
    Tendsto u l (𝓝 v) := by
  rw [← tendsto_sub_nhds_zero_iff]
  apply tendsto_zero_dom (f := fun a x => f a x - v x) _ (hg.add (Lp.memLp v).norm)
  · filter_upwards [hb] with a ha
    filter_upwards [ha] with x hx
    exact (norm_sub_le _ _).trans (add_le_add_left hx _)
  · filter_upwards [ht] with x hx
    exact tendsto_sub_nhds_zero_iff.mpr hx
  filter_upwards [he] with a ha
  exact (ha.sub .rfl).trans (Lp.coeFn_sub _ _).symm

theorem tendsto_lowPass (u : CField d) :
    Tendsto (fun n : ℕ => lowPass n u) atTop (𝓝 u) := by
  have ht : Tendsto (fun n : ℕ => FT (lowPass n u)) atTop (𝓝 (FT u)) := by
    refine tendsto_dom (f := fun n ξ => if ‖ξ‖ ≤ (n:ℝ) then FT u ξ else 0)
      (.of_forall fun n => (lowPass_ae n u).mono fun _ h => h.symm) (Lp.memLp (FT u)).norm ?_ ?_
    · filter_upwards with n
      filter_upwards with ξ
      split <;> simp
    filter_upwards with ξ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖ξ‖)] with n hn
    rw [ite_eq_left hn]
  simpa only [Function.comp_def,FT.symm_apply_apply] using
    ((FT.symm.continuous.tendsto _).comp ht)

end FLRW
