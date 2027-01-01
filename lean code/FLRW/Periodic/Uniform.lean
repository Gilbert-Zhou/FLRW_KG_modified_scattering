import FLRW.Band.ODE

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}


section Uniform
variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set Y} {g f : ℝ → Y → E}

theorem uniform_near (hk : IsCompact K) (t : ℝ) (h : Continuous (Function.uncurry g))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 t, ∀ z ∈ K, ‖g r z-g t z‖ < ε := by
  apply hk.eventually_forall_of_forall_eventually
  intro z _
  have hc : Continuous (fun p : ℝ × Y => ‖g p.1 p.2 - g t p.2‖) :=
    (h.sub (h.comp (continuous_const.prodMk continuous_snd))).norm
  exact (hc.tendsto (t,z)).eventually (gt_mem_nhds (by simpa))

theorem uniform_deriv (hk : IsCompact K) (t : ℝ) (h : Continuous (Function.uncurry g))
    (hd : ∀ r z, HasDerivAt (fun x => f x z) (g r z) r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 t, ∀ z ∈ K, ‖f r z-f t z-(r-t) • g t z‖ ≤ ε*‖r-t‖ := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (uniform_near hk t h he)
  filter_upwards [Metric.ball_mem_nhds t hδ] with r hr z hz
  let F (x : ℝ) := f x z - (x-t) • g t z
  have hh (x : ℝ) : HasDerivAt F (g x z - g t z) x := by
    have hh' := ((hasDerivAt_id' x).sub_const t).smul_const (g t z)
    rw [one_smul] at hh'
    exact (hd x z).sub hh'
  have hx := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hh x).hasDerivWithinAt) (fun x hx => (hb hx z hz).le)
    (Metric.mem_ball_self hδ) hr
  simpa only [F,sub_self,zero_smul,sub_zero,sub_right_comm (f r z) _ (f t z)] using hx

end Uniform
end FLRW
