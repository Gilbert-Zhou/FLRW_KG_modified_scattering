import FLRW.Short.Operator
import FLRW.Short.Comparison

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s C R : ℝ} {D : Data d} {E F : Set ℝ}

def traceConst (M : Model d) := M.backwardBound 0 * (1+|M.h|)

lemma traceConst_pos (M : Model d) : 0 < M.traceConst :=
  mul_pos (M.backwardBound_pos 0) (by positivity)

lemma initialAmp_bound (M : Model d) (hs : 1/2 ≤ s) (hd : InData s D) :
    HBound s 0 (M.initialAmp D) (M.traceConst * dataNorm s D) := by
  refine ⟨M.initialAmp_mem hs hd,?_⟩
  rw [traceConst,mul_assoc]
  exact ((M.initialAmp_spec hs hd).backward le_rfl le_rfl (hd.initialScale M.h)).trans
    (mul_le_mul_of_nonneg_left (dataNorm_initialScale hd _) (M.backwardBound_pos _).le)

def shortData (M : Model d) (s R : ℝ) (E F : Set ℝ) (D : Data d) :=
  M.initialData (M.shortMap s 0 R E F (M.initialAmp D))

def traceBall (M : Model d) (s R : ℝ) : Set (Data d) :=
  {D | InData s D ∧ HBound s 0 (M.initialAmp D) (R/2)}

def shortDomain (M : Model d) (s R : ℝ) (E F : Set ℝ) : Set (Data d) :=
  {D | D ∈ M.traceBall s R ∧ M.shortData s R E F D ∈ M.traceBall s R}

namespace Window
variable (h : M.Window s 0 C R forwardTime)
include h

lemma short_data (hd : D ∈ M.traceBall s R) (E F : Set ℝ) :
    InData s (M.shortData s R E F D) ∧
    M.initialAmp (M.shortData s R E F D) = M.shortMap s 0 R E F (M.initialAmp D) := by
  have hi := (h.short_bound hd.2 E F).1
  exact ⟨M.initialData_mem (h.ctl.regular.half M).le hi,
    M.initialAmp_data (h.ctl.regular.half M).le hi⟩

theorem short_data_maps (E F : Set ℝ) :
    (DataSpace d s).Maps (DataSpace d s) (M.shortData s R E F) (M.traceBall s R) := by
  have hs := (h.ctl.regular.half M).le
  have hu : M.traceBall s R ⊆ (DataSpace d s).carrier := fun _ hD => hD.1
  refine Domain.Maps.of_near hu (fun _ hD => (h.short_data hD E F).1)
    (fun _ _ _ _ => dataNorm_nonneg _ _) ?_
  intro D hd
  have ht := h.short_limit hd.2 E F ((Domain.near_mem (A := DataSpace d s) (U := M.traceBall s R) (x := D)).mono fun _ he => he.2)
    (M.initialAmp_near hs hu hd)
  have hh := ht.tends.const_mul ((1+|M.h|)*M.forwardBound 0)
  rw [mul_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => dataNorm_nonneg _ _) ?_ hh
  filter_upwards [ht.near] with X hx
  exact M.initialData_dist hs hx ht.atLimit

lemma short_inv (hd : D ∈ M.shortDomain s R E F) :
    M.shortData s R F E (M.shortData s R E F D) = D := by
  have he := (h.short_data hd.1 E F).2
  have hh := hd.2.2
  rw [he] at hh
  change M.initialData (M.shortMap s 0 R F E (M.initialAmp (M.shortData s R E F D))) = D
  rw [he,h.inverse hd.1.2 hh,
    M.initialData_amp (h.ctl.regular.half M).le hd.1.1]

end Window
end FLRW.Model
