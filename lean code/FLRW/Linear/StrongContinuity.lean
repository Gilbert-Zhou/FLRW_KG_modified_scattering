import FLRW.Linear.EnergyLimit

/-! Joint continuity of the exact propagator and inverse for paths of finite energy. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace FLRW
variable {d : ℕ} {s t : ℝ} {w : CField d} {u v : Data d}

theorem dataNorm_triangle {x : Data d} (hu : InData s u) (hv : InData s v) (hx : InData s x) :
    dataNorm s (u-x) ≤ dataNorm s (u-v) + dataNorm s (v-x) := by
  simpa only [sub_add_sub_cancel] using dataNorm_add_le (hu.sub hv) (hv.sub hx)

theorem dataNorm_symm (u v : Data d) (hu : InData s u) (hv : InData s v) :
    dataNorm s (u-v) = dataNorm s (v-u) := by
  simp only [dataNorm,Prod.fst_sub,Prod.snd_sub,map_sub]
  rw [hNorm_sub_eq_dist hu.1 hv.1,hNorm_sub_eq_dist hu.2 hv.2,
    hNorm_sub_eq_dist hv.1 hu.1,hNorm_sub_eq_dist hv.2 hu.2,
    dist_comm (coord hu.1),dist_comm (coord hu.2)]

theorem eventually_forward_local (t : ℝ) : ∀ᶠ y in 𝓝[forwardTime] t, 0 ≤ y ∧ y ≤ t+1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show t < t+1 by linarith))] with y h hy
  exact ⟨h,le_of_lt hy⟩

namespace Model
variable (M : Model d)

theorem wave_onPath (he : InH (1/2) 0 w) (hw : InH s 0 w) :
    (DataSpace d s).OnPath (M.wave he) := by
  have hdata (y : ℝ) (hy : 0 ≤ y) : InData s (M.wave he y) :=
    ((M.wave_spec he hy).iff_data hy).mpr hw
  refine ⟨hdata,?_⟩
  intro t ht
  have hlim : Tendsto (fun y => 2 * ∫ ξ, M.waveDifference s w t y ξ)
      (𝓝[forwardTime] t) (𝓝 0) := by
    simpa using (M.waveDifference_limit hw ht).const_mul 2
  refine tendsto_scaled_sq_zero (Eventually.of_forall fun _ => dataNorm_nonneg _ _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  refine (dataNorm_le_sq ((hdata y hy).sub (hdata t ht))).trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [freqPair_sub (M.wave he y) (M.wave he t),M.wave_spec he hy,
    M.wave_spec he ht] with ξ hd h1 h2
  rw [dataDensity,hd,Pi.sub_apply,h1,h2]
  rfl

variable {M} {a : Amplitude d} {U : Path d}

theorem spectral_onPath_forward (hs : 1/2 ≤ s)
    (h : ∀ y ≥ (0:ℝ), M.Spectral y (a y) (U y)) (ha : (H d s 0).OnPath a) :
    (DataSpace d s).OnPath U := by
  have hA (y : ℝ) (hy : 0 ≤ y) : InH s 0 (a y) := ha.1 y hy
  have hU (y : ℝ) (hy : 0 ≤ y) : InData s (U y) := ((h y hy).iff_data hy).mpr (hA y hy)
  refine ⟨hU,?_⟩
  intro t ht
  have he := (hA t ht).mono hs le_rfl
  let V := M.wave he
  have hV : (DataSpace d s).OnPath V := M.wave_onPath he (hA t ht)
  have hv : V t = U t := (M.wave_spec he ht).unique_data (h t ht)
  have hlim : Tendsto (fun y => M.forwardBound (t+1) * hNorm s 0 (a y-a t) +
      dataNorm s (V y - V t)) (𝓝[forwardTime] t) (𝓝 0) := by
    have hh := ((ha.2 t ht).const_mul (M.forwardBound (t+1))).add (hV.2 t ht)
    rw [mul_zero,add_zero] at hh
    exact hh
  refine squeeze_zero' (Eventually.of_forall fun _ => dataNorm_nonneg _ _) ?_ hlim
  filter_upwards [eventually_forward_local t] with y hy
  rw [hv]
  refine (dataNorm_triangle (hU y hy.1) (show InData s (V y) from hV.1 y hy.1) (hU t ht)).trans
    (add_le_add_left ?_ _)
  exact ((h y hy.1).sub (M.wave_spec he hy.1)).forward hy.1 hy.2
    ((hA y hy.1).sub (hA t ht))

theorem spectral_onPath_backward (hs : 1/2 ≤ s)
    (h : ∀ y ≥ (0:ℝ), M.Spectral y (a y) (U y)) (hu : (DataSpace d s).OnPath U) :
    (H d s 0).OnPath a := by
  have hU (y : ℝ) (hy : 0 ≤ y) : InData s (U y) := hu.1 y hy
  have hA (y : ℝ) (hy : 0 ≤ y) : InH s 0 (a y) := ((h y hy).iff_data hy).mp (hU y hy)
  refine ⟨hA,?_⟩
  intro t ht
  have he := (hA t ht).mono hs le_rfl
  let V := M.wave he
  have hV : (DataSpace d s).OnPath V := M.wave_onPath he (hA t ht)
  have hv : V t = U t := (M.wave_spec he ht).unique_data (h t ht)
  have hlim : Tendsto (fun y => M.backwardBound (t+1) *
      (dataNorm s (U y-U t) + dataNorm s (V y-V t))) (𝓝[forwardTime] t) (𝓝 0) := by
    have hh := ((hu.2 t ht).add (hV.2 t ht)).const_mul (M.backwardBound (t+1))
    rw [add_zero,mul_zero] at hh
    exact hh
  refine squeeze_zero' (Eventually.of_forall fun _ => hNorm_nonneg _ _ _) ?_ hlim
  filter_upwards [eventually_forward_local t] with y hy
  have hVy : InData s (V y) := hV.1 y hy.1
  refine (((h y hy.1).sub (M.wave_spec he hy.1)).backward hy.1 hy.2
    ((hU y hy.1).sub hVy)).trans (mul_le_mul_of_nonneg_left ?_ (M.backwardBound_pos _).le)
  rw [hv,dataNorm_symm (V y) (U t) hVy (hU t ht)]
  exact dataNorm_triangle (hU y hy.1) (hU t ht) hVy

theorem spectral_onPath_iff (hs : 1/2 ≤ s)
    (h : ∀ y ≥ (0:ℝ), M.Spectral y (a y) (U y)) :
    (DataSpace d s).OnPath U ↔ (H d s 0).OnPath a :=
  ⟨spectral_onPath_backward hs h,spectral_onPath_forward hs h⟩

theorem source_onPath (M : Model d) (hs : 1/2 ≤ s) {F : ℝ → RField d}
    (hF : (H d (s-1/2) 0).OnPath (fun y => complexify (F y))) :
    (H d s 0).OnPath (fun y => M.source y (F y)) := by
  apply spectral_onPath_backward (U := fun y => (0,F y)) hs (fun y hy => M.source_spec hy _)
  refine ⟨fun y hy => inData_force (hF.1 y hy),?_⟩
  intro t ht
  refine (hF.2 t ht).congr' ?_
  filter_upwards with y
  change hNorm (s-1/2) 0 (complexify (F y) - complexify (F t)) =
    dataNorm s (((0,F y) : Data d) - (0,F t))
  simp [dataNorm]

end Model
end FLRW
