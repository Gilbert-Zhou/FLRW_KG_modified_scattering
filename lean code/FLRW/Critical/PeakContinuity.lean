import FLRW.Critical.Peaks

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {d : ℕ} {X : Type*} {l : Filter X} {s b : ℝ} {U : X → CField d} {u : CField d}

theorem HTendsto.peak (h : HTendsto s 0 U l u) (hs : (d:ℝ)/2 < s) :
    Tendsto (fun z => supNorm (U z)) l (𝓝 (supNorm u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := h.tends.const_mul (embeddingConst d s)
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) ?_ ht
  filter_upwards [h.near] with z hz
  rw [Real.norm_eq_abs]
  exact (((hz.bounded hs).1.abs_sub (h.atLimit.bounded hs).1)).trans
    (((hz.sub h.atLimit).bounded hs).2)

theorem HTendsto.real_peak {V : X → RField d} {v : RField d}
    (h : HTendsto s 0 (fun z => complexify (V z)) l (complexify v)) (hs : (d:ℝ)/2 < s) :
    Tendsto (fun z => supNorm (V z)) l (𝓝 (supNorm v)) := by
  have he (w : RField d) (hw : InH s 0 (complexify w)) :
      supNorm (complexify w) = supNorm w := by
    have hb := (hw.bounded hs).1.of_complexify
    exact le_antisymm hb.1.complexify.2 hb.2
  rw [← he v h.atLimit]
  exact (h.peak hs).congr' (h.near.mono fun z hz => he _ hz)

namespace Model
variable {M : Model d} {Y : X → ℝ} {y : ℝ} {I : Set ℝ} {a : Amplitude d}

theorem size_limit (hs : M.Regular s) (hy : 0 ≤ y) (ht : Tendsto Y l (𝓝[forwardTime] y))
    (hu : HTendsto s 0 U l u) :
    Tendsto (fun z => M.amplitudeSize (Y z) (U z)) l (𝓝 (M.amplitudeSize y u)) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hs.1
  have hp : 0 ≤ b := by linarith [M.d_pos]
  have hh := hs.half M
  have h0 := M.disp_limit hy ht (hu.atLimit.half hh)
    (hu.near.mono fun _ hi => hi.half hh) (hu.L2 (hs.pos M))
  have h1 := (complexify.continuous.tendsto _).comp h0
  have h2 := (M.disp_bound hh hy hu.atLimit).mono
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sqrt_nonneg _))
  have h3 : HTendsto b 0 (fun z => complexify (M.disp (Y z) (U z))) l
      (complexify (M.disp y u)) := by
    apply HTendsto.of_L2 hp hb' 0 h2 _ h1
    filter_upwards [ht.eventually self_mem_nhdsWithin,hu.bound] with z hz h
    exact (M.disp_bound hh hz h.1).mono (mul_le_mul_of_nonneg_left h.2 (sqrt_nonneg _))
  exact (hu.peak hs.1).max (h3.real_peak hb)

theorem Trajectory.size_cont (h : M.Trajectory s 0 I a) :
    ContinuousOn (fun t => M.amplitudeSize t (a t)) I :=
  fun _ ht => size_limit h.regular (h.sub ht)
    (Y := id) (tendsto_id.mono_right (nhdsWithin_mono _ h.sub)) (h.limit ht)

end Model
end FLRW
