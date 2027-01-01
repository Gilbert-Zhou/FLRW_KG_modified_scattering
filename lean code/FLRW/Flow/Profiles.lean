import FLRW.Flow.Correspondence
import FLRW.ScatteringDefinitions

/-! Comparison by the exact linear solution and uniqueness of both profiles. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {u v l w : Path d} {a : Amplitude d} {X Y : CField d}

theorem Compares.position (hc : Compares u v) :
    Tendsto (fun t => ‖(u t).1 - (v t).1‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_right (norm_nonneg _)) hc

theorem Compares.velocity (hc : Compares u v) :
    Tendsto (fun t => ‖(u t).2 - (v t).2‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_add_of_nonneg_left (norm_nonneg _)) hc

theorem Compares.zlimit (hc : Compares u v)
    (hv : Tendsto (fun t => M.Z t (v t)) atTop (𝓝 X)) :
    Tendsto (fun t => M.Z t (u t)) atTop (𝓝 X) := by
  have h := hc.position.add (hc.velocity.const_mul M.m⁻¹)
  rw [mul_zero,add_zero] at h
  have h0 : Tendsto (fun t => M.Z t (u t) - M.Z t (v t)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h
    rw [← M.Z_sub]
    exact M.Z_norm _ _
  simpa only [zero_add,sub_add_cancel] using h0.add hv

theorem AmplitudeOf.zlimit (he : M.AmplitudeOf u (fun _ => X)) :
    Tendsto (fun t => M.Z t (M.v u t)) atTop (𝓝 X) := by
  have h := (linearAt_iff (time_nonneg le_rfl)).mp (he 0 le_rfl)
  exact M.spectral_limit h.1 he.spectral

theorem Ordinary.zlimit (ho : M.Ordinary u) :
    ∃ X : CField d, InH (1/2) 0 X ∧ Tendsto (fun t => M.Z t (M.v u t)) atTop (𝓝 X) := by
  obtain ⟨l,hl,hc⟩ := ho
  obtain ⟨X,hX,he⟩ := hl.amplitude le_rfl
  exact ⟨X,hX,hc.zlimit he.zlimit⟩

theorem comparison_unique (hl : M.PhysicalLinear (1/2) l) (hw : M.PhysicalLinear (1/2) w)
    (hc : Compares (M.v u) (M.v l)) (hc' : Compares (M.v u) (M.v w)) :
    EqOn l w forwardTime := by
  obtain ⟨X,_,he⟩ := hl.amplitude le_rfl
  obtain ⟨Y,_,he'⟩ := hw.amplitude le_rfl
  have h := tendsto_nhds_unique (hc.zlimit he.zlimit) (hc'.zlimit he'.zlimit)
  exact he.unique_path he' (fun _ _ => h)

theorem Aprofile.unique (hx : M.Aprofile a X) (hy : M.Aprofile a Y) : X = Y :=
  profile_unique_of_asymptotic M.κ M.k M.k_pos hx hy

theorem Zprofile.logarithmic (hx : M.Zprofile u X) :
    M.Aprofile (fun y => M.Z (time y) (M.v u (time y))) X := by
  unfold Zprofile at hx
  unfold Aprofile
  refine (hx.comp tendsto_time).congr' ?_
  filter_upwards with y
  simp only [Function.comp_apply,ell_time]

theorem Zprofile.unique (hx : M.Zprofile u X) (hy : M.Zprofile u Y) : X = Y :=
  hx.logarithmic.unique hy.logarithmic

theorem Zprofile.zero_of_ordinary (hx : M.Zprofile u X) (ho : M.Ordinary u) : X = 0 := by
  obtain ⟨Y,_,hY⟩ := ho.zlimit
  have hx' := hx.logarithmic
  unfold Aprofile at hx'
  have h := (hY.comp tendsto_time).sub hx'
  rw [sub_zero] at h
  apply rotate_limit_zero M.κ M.k M.k_pos M.κ_ne_zero (w := Y)
  refine h.congr' ?_
  filter_upwards with y
  dsimp only [Function.comp_apply]
  rw [sub_sub_cancel]
  rfl

theorem Zprofile.not_ordinary (hx : M.Zprofile u X) (hne : X ≠ 0) : ¬M.Ordinary u :=
  fun ho => hne (hx.zero_of_ordinary ho)

end FLRW.Model
