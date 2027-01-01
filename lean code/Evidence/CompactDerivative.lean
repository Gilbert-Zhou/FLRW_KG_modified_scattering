import FLRW.Band.ODE
open Set Filter Topology FLRW
#check IsCompact.eventually_forall_of_forall_eventually
#check Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
#check hasDerivAt_iff_isLittleO
#check Asymptotics.isLittleO_iff
#print axioms IsCompact.eventually_forall_of_forall_eventually
#print axioms Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
#print axioms hasDerivAt_iff_isLittleO
#print axioms Asymptotics.isLittleO_iff
example {Y : Type*} [TopologicalSpace Y] {K : Set Y} (hk : IsCompact K)
    (t : ℝ) (g : ℝ → Y → ℝ) (h : Continuous (Function.uncurry g))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r in 𝓝 t, ∀ z ∈ K, ‖g r z-g t z‖ < ε := by
  apply hk.eventually_forall_of_forall_eventually
  intro z _
  have hc : Continuous (fun p : ℝ × Y => ‖g p.1 p.2 - g t p.2‖) :=
    (h.sub (h.comp (continuous_const.prodMk continuous_snd))).norm
  exact (hc.tendsto (t,z)).eventually (gt_mem_nhds (by simpa))
