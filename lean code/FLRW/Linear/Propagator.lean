import FLRW.Linear.LocalComparison

/-! Bounded propagation and source gain on compact time intervals. -/
noncomputable section
open Real MeasureTheory Set
namespace FLRW
variable {d : ℕ} {s : ℝ} {u v : Data d}

theorem InData.add (h : InData s u) (h' : InData s v) : InData s (u+v) := by
  simp only [InData,Prod.fst_add,Prod.snd_add,map_add]
  exact ⟨h.1.add h'.1,h.2.add h'.2⟩

theorem InData.weaken (h : InData s u) {b : ℝ} (hb : b ≤ s) : InData b u :=
  ⟨h.1.mono (by linarith) le_rfl, h.2.mono (by linarith) le_rfl⟩

theorem dataNorm_add_le (h : InData s u) (h' : InData s v) :
    dataNorm s (u+v) ≤ dataNorm s u + dataNorm s v := by
  simp only [dataNorm,Prod.fst_add,Prod.snd_add,map_add]
  exact (add_le_add (hNorm_add_le h.1 h'.1) (hNorm_add_le h.2 h'.2)).trans_eq (by ring)

theorem inData_force {F : RField d} (h : InH (s-1/2) 0 (complexify F)) :
    InData s (0,F) := ⟨by rw [map_zero]; exact inH_zero _ _,h⟩

@[simp] theorem dataNorm_force (F : RField d) (s : ℝ) :
    dataNorm s (0,F) = hNorm (s-1/2) 0 (complexify F) := by simp [dataNorm]

namespace Model
variable {M : Model d} {w : CField d} {t R : ℝ}

def forwardBound (M : Model d) (R : ℝ) := √(2 * M.localLower R) * √M.energyBound
def backwardBound (M : Model d) (R : ℝ) := √M.energyBound * √(M.localUpper R)

theorem forwardBound_pos (M : Model d) (R : ℝ) : 0 < M.forwardBound R :=
  mul_pos (sqrt_pos.mpr (mul_pos (by norm_num) (M.localLower_pos R)))
    (sqrt_pos.mpr M.energyBound_pos)
theorem backwardBound_pos (M : Model d) (R : ℝ) : 0 < M.backwardBound R :=
  mul_pos (sqrt_pos.mpr M.energyBound_pos) (sqrt_pos.mpr (M.localUpper_pos R))

theorem Spectral.forward (h : M.Spectral t w u) (ht : 0 ≤ t) (hR : t ≤ R) (hw : InH s 0 w) :
    dataNorm s u ≤ M.forwardBound R * hNorm s 0 w := by
  rw [forwardBound,mul_assoc]
  exact (dataNorm_le_action ht hR (h.inAction ht hw)).trans
    (mul_le_mul_of_nonneg_left (h.action_le ht hw) (sqrt_nonneg _))

theorem Spectral.backward (h : M.Spectral t w u) (ht : 0 ≤ t) (hR : t ≤ R) (hu : InData s u) :
    hNorm s 0 w ≤ M.backwardBound R * dataNorm s u := by
  rw [backwardBound,mul_assoc]
  exact (h.hNorm_le ht ((action_iff_data ht).mpr hu)).trans
    (mul_le_mul_of_nonneg_left (M.action_le_dataNorm ht hR hu) (sqrt_nonneg _))

theorem Spectral.force_gain {F : RField d} (h : M.Spectral t w (0,F))
    (ht : 0 ≤ t) (hR : t ≤ R) (hF : InH (s-1/2) 0 (complexify F)) :
    HBound s 0 w (M.backwardBound R * hNorm (s-1/2) 0 (complexify F)) :=
  ⟨(h.iff_data ht).mp (inData_force hF), by
    simpa only [dataNorm_force] using h.backward ht hR (inData_force hF)⟩

def wave (M : Model d) (hw : InH (1/2) 0 w) : Path d :=
  fun y => M.propagate (le_max_right y 0) hw

theorem wave_spec (M : Model d) (hw : InH (1/2) 0 w) (ht : 0 ≤ t) :
    M.Spectral t w (M.wave hw t) := by
  have h : M.Spectral (max t 0) w (M.wave hw t) := M.propagate_spec _ hw
  rwa [max_eq_left ht] at h

def dataAmplitude (M : Model d) (ht : 0 ≤ t) (hu : InData (1/2) u) :=
  M.extract ht ((action_iff_data ht).mpr hu)

theorem dataAmplitude_spec (M : Model d) (ht : 0 ≤ t) (hu : InData (1/2) u) :
    M.Spectral t (M.dataAmplitude ht hu) u :=
  M.extract_spec ht ((action_iff_data ht).mpr hu)

def source (M : Model d) (t : ℝ) (F : RField d) : CField d :=
  M.dataAmplitude (le_max_right t 0)
    (show InData (1/2) (0,F) from inData_force (by rw [sub_self]; exact inH_basic _))

theorem source_spec (M : Model d) (ht : 0 ≤ t) (F : RField d) :
    M.Spectral t (M.source t F) (0,F) := by
  have h : M.Spectral (max t 0) (M.source t F) (0,F) := M.dataAmplitude_spec _ _
  rwa [max_eq_left ht] at h

theorem source_gain (M : Model d) (ht : 0 ≤ t) (hR : t ≤ R) {F : RField d}
    (hF : InH (s-1/2) 0 (complexify F)) :
    HBound s 0 (M.source t F) (M.backwardBound R * hNorm (s-1/2) 0 (complexify F)) :=
  (M.source_spec ht F).force_gain ht hR hF

end Model
end FLRW
