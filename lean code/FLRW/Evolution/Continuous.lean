import FLRW.Evolution.Estimate

noncomputable section
open Real Filter Set Topology
namespace FLRW.Model
variable {d : ℕ} (M : Model d) {x : CField d} {y s r R : ℝ}
  {X : Type*} {l : Filter X} {U : X → CField d} {Y : X → ℝ}

theorem disp_limit (hy : 0 ≤ y) (ht : Tendsto Y l (𝓝[forwardTime] y))
    (hx : InH (1/2) 0 x) (hi : ∀ᶠ z in l, InH (1/2) 0 (U z))
    (hu : Tendsto U l (𝓝 x)) :
    Tendsto (fun z => M.disp (Y z) (U z)) l (𝓝 (M.disp y x)) := by
  have hf : Tendsto (fun z => M.disp (Y z) x) l (𝓝 (M.disp y x)) :=
    by
      have hh := Tendsto.comp (show Tendsto (fun t => M.disp t x) (𝓝[forwardTime] y) (𝓝 (M.disp y x)) from M.disp_fixed hx y hy) ht
      exact hh
  have hn := (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (√M.energyBound)
  rw [mul_zero] at hn
  have hd : Tendsto (fun z => M.disp (Y z) (U z) - M.disp (Y z) x) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hn
    filter_upwards [ht.eventually self_mem_nhdsWithin,hi] with z hz hi'
    exact M.disp_sub hz hi' hx
  simpa only [sub_add_cancel,zero_add] using hd.add hf

theorem forcing_limit (hs : M.Regular s) (hy : 0 ≤ y) (ht : Tendsto Y l (𝓝[forwardTime] y))
    (hx : HBound s r x R) (hi : ∀ᶠ z in l, HBound s r (U z) R) (hu : Tendsto U l (𝓝 x)) :
    Tendsto (fun z => M.forcing (Y z) (U z)) l (𝓝 (M.forcing y x)) := by
  obtain ⟨K,hk,hK⟩ := M.disp_sup hs r
  have hp := zero_lt_one.trans_le hk
  have h0 := hK _ hy _ hx.1
  have hl := h0.2.trans (mul_le_mul_of_nonneg_left hx.2 hp.le)
  have h := M.disp_limit hy ht (hx.1.half (hs.half M))
    (hi.mono fun _ hz => hz.1.half (hs.half M)) hu
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul (M.p * (K*R)^M.k)
  rw [mul_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [ht.eventually self_mem_nhdsWithin,hi] with z hz hi'
  have h1 := hK _ hz _ hi'.1
  exact M.powerField_lipschitz h1.1 (h1.2.trans (mul_le_mul_of_nonneg_left hi'.2 hp.le)) h0.1 hl

theorem rhs_limit (hs : M.Regular s) (hy : 0 ≤ y) (ht : Tendsto Y l (𝓝[forwardTime] y))
    (hx : HBound s r x R) (hi : ∀ᶠ z in l, HBound s r (U z) R) (hu : Tendsto U l (𝓝 x)) :
    Tendsto (fun z => M.rhs (Y z) (U z)) l (𝓝 (M.rhs y x)) := by
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hf := M.forcing_limit hs hy ht hx hi hu
  have hp : Tendsto (fun z => (time (Y z), M.forcing (Y z) (U z))) l
      (𝓝 (time y,M.forcing y x)) :=
    (Tendsto.comp (time_cont.tendsto y) ht').prodMk_nhds hf
  have hu' : Tendsto (fun z => M.source (time (Y z)) (M.forcing (Y z) (U z))) l
      (𝓝 (M.source (time y) (M.forcing y x))) :=
    by
      have hh := Tendsto.comp (M.source_joint.tendsto (time y,M.forcing y x)) hp
      exact hh
  exact (Tendsto.comp (M.logRate_cont.tendsto y) ht').smul hu'

theorem rhs_continuous (hs : M.Regular s) {I : Set ℝ} {u : Amplitude d}
    (hI : I ⊆ forwardTime) (hu : ContinuousOn u I) (hb : ∀ y ∈ I, HBound s r (u y) R) :
    ContinuousOn (fun y => M.rhs y (u y)) I := by
  intro y hy
  have ht : Tendsto id (𝓝[I] y) (𝓝[forwardTime] y) := tendsto_id.mono_right
    (nhdsWithin_mono _ hI)
  exact M.rhs_limit hs (hI hy) ht (hb _ hy)
    (Eventually.mono self_mem_nhdsWithin hb) (hu _ hy)

end FLRW.Model
