import FLRW.Flow.Paths

/-! Real initial data at t=0 correspond to amplitudes by an exact homeomorphism.
Both directions are independent of the chosen order. -/
noncomputable section
open Set Filter MeasureTheory
namespace FLRW
variable {d : ℕ} {s : ℝ} {D E : Data d} {x y : CField d}

theorem InData.initialScale (hu : InData s D) (a : ℝ) :
    InData s (scalePair a 0 D) := by
  simp only [InData,scalePair,T_zero,Real.one_rpow,one_smul,div_one,map_add,map_smul]
  exact ⟨hu.1,hu.2.add ((hu.1.mono (by linarith) le_rfl).real_smul _)⟩

theorem dataNorm_initialScale (hu : InData s D) (a : ℝ) :
    dataNorm s (scalePair a 0 D) ≤ (1+|a|) * dataNorm s D := by
  have hp := hu.1.weaken (by linarith : s-1/2 ≤ s+1/2) le_rfl
  simp only [dataNorm,scalePair,T_zero,Real.one_rpow,one_smul,div_one,map_add,map_smul]
  have h := hNorm_add_le hu.2 (hp.1.real_smul a)
  rw [hNorm_real_smul hp.1] at h
  nlinarith [mul_le_mul_of_nonneg_left hp.2 (abs_nonneg a),
    mul_nonneg (abs_nonneg a) (hNorm_nonneg (s-1/2) 0 (complexify D.2))]

theorem Domain.maps_of_lipschitz {X Y : Type*} {A : Domain X} {B : Domain Y}
    {f : X → Y} {U : Set X} {C : ℝ} (hC : 0 < C) (hu : U ⊆ A.carrier)
    (hf : MapsTo f U B.carrier)
    (h : ∀ x ∈ U, ∀ y ∈ U, B.dist (f y) (f x) ≤ C * A.dist y x) : A.Maps B f U := by
  refine ⟨hu,hf,fun x hx ε hε => ⟨ε / C,div_pos hε hC,?_⟩⟩
  intro y hy hxy
  exact lt_of_le_of_lt (h x hx y hy) ((lt_div_iff₀' hC).mp hxy)

namespace Model
variable (M : Model d)

open Classical in
def initialAmp (D : Data d) : CField d :=
  if h : InData (1/2) D then M.dataAmplitude (t := 0) le_rfl (h.initialScale M.h) else 0

open Classical in
def initialData (w : CField d) : Data d :=
  if h : InH (1/2) 0 w then scalePair (-M.h) 0 (M.wave h 0) else 0

theorem initialAmp_spec (hs : 1/2 ≤ s) (hu : InData s D) :
    M.Spectral 0 (M.initialAmp D) (scalePair M.h 0 D) := by
  rw [initialAmp,dif_pos (hu.weaken hs)]
  exact M.dataAmplitude_spec le_rfl _

theorem initialData_spec (hs : 1/2 ≤ s) (hw : InH s 0 x) :
    M.Spectral 0 x (scalePair M.h 0 (M.initialData x)) := by
  rw [initialData,dif_pos (hw.mono hs le_rfl),scalePair_add _ _ le_rfl,
    add_neg_cancel,scalePair_zero]
  exact M.wave_spec _ le_rfl

theorem initialAmp_mem (hs : 1/2 ≤ s) (hu : InData s D) : InH s 0 (M.initialAmp D) :=
  ((M.initialAmp_spec hs hu).iff_data le_rfl).mp (hu.initialScale M.h)

theorem initialData_mem (hs : 1/2 ≤ s) (hw : InH s 0 x) : InData s (M.initialData x) := by
  have h := (((M.initialData_spec hs hw).iff_data le_rfl).mpr hw).initialScale (-M.h)
  rwa [scalePair_add _ _ le_rfl,neg_add_cancel,scalePair_zero] at h

theorem initialData_amp (hs : 1/2 ≤ s) (hu : InData s D) :
    M.initialData (M.initialAmp D) = D :=
  (scaleEquiv d M.h (t := 0) le_rfl).injective
    ((M.initialData_spec hs (M.initialAmp_mem hs hu)).unique_data (M.initialAmp_spec hs hu))

theorem initialAmp_data (hs : 1/2 ≤ s) (hw : InH s 0 x) :
    M.initialAmp (M.initialData x) = x :=
  (M.initialAmp_spec hs (M.initialData_mem hs hw)).unique_amp (M.initialData_spec hs hw) le_rfl

theorem initialAmp_dist (hs : 1/2 ≤ s) (hu : InData s D) (hv : InData s E) :
    hNorm s 0 (M.initialAmp D - M.initialAmp E) ≤
      M.backwardBound 0 * (1+|M.h|) * dataNorm s (D-E) := by
  have he := (M.initialAmp_spec hs hu).sub (M.initialAmp_spec hs hv)
  have hsub : scalePair M.h 0 D - scalePair M.h 0 E = scalePair M.h 0 (D-E) :=
    (map_sub (scaleEquiv d M.h (t := 0) le_rfl) D E).symm
  rw [hsub] at he
  rw [mul_assoc]
  exact (he.backward le_rfl le_rfl ((hu.sub hv).initialScale _)).trans
    (mul_le_mul_of_nonneg_left (dataNorm_initialScale (hu.sub hv) _) (M.backwardBound_pos _).le)

theorem initialData_dist (hs : 1/2 ≤ s) (hx : InH s 0 x) (hy : InH s 0 y) :
    dataNorm s (M.initialData x - M.initialData y) ≤
      (1+|M.h|) * M.forwardBound 0 * hNorm s 0 (x-y) := by
  have he := (M.initialData_spec hs hx).sub (M.initialData_spec hs hy)
  have h := dataNorm_initialScale ((he.iff_data le_rfl).mpr (hx.sub hy)) (-M.h)
  have hsub : scalePair M.h 0 (M.initialData x) - scalePair M.h 0 (M.initialData y) =
      scalePair M.h 0 (M.initialData x - M.initialData y) :=
    (map_sub (scaleEquiv d M.h (t := 0) le_rfl) _ _).symm
  rw [hsub,scalePair_add _ _ le_rfl,neg_add_cancel,scalePair_zero,abs_neg] at h
  rw [hsub] at he
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (he.forward le_rfl le_rfl (hx.sub hy))
    (by positivity))

theorem initialHomeo (hs : 1/2 ≤ s) :
    (DataSpace d s).HomeoOn (H d s 0) M.initialAmp M.initialData
      (DataSpace d s).carrier (H d s 0).carrier := by
  have ha : MapsTo M.initialAmp (DataSpace d s).carrier (H d s 0).carrier :=
    fun _ hu => M.initialAmp_mem hs hu
  have hd : MapsTo M.initialData (H d s 0).carrier (DataSpace d s).carrier :=
    fun _ hw => M.initialData_mem hs hw
  exact ⟨Domain.maps_of_lipschitz (mul_pos (M.backwardBound_pos 0) (by positivity : 0 < 1+|M.h|))
    (Subset.refl _) ha (fun _ hx _ hy => M.initialAmp_dist hs hy hx),
    Domain.maps_of_lipschitz (mul_pos (by positivity : 0 < 1+|M.h|) (M.forwardBound_pos 0))
      (Subset.refl _) hd (fun _ hx _ hy => M.initialData_dist hs hy hx),
    ha,hd,fun _ hu => M.initialData_amp hs hu,fun _ hw => M.initialAmp_data hs hw⟩

end Model
end FLRW
