import FLRW.Evolution.FixedLimit
import FLRW.Evolution.ShortWindow

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r C R D : ℝ} {I E F : Set ℝ}
  {a b : Amplitude d} {u v : CField d}

/-- The trace at a second anchor. Use Iic 0 for the initial trace and
univ for the limiting trace. -/
def endAt (M : Model d) (I E F : Set ℝ) (u : CField d) (a : Amplitude d) :=
  u + (∫ t in F, M.cropped I a t) - ∫ t in E, M.cropped I a t

lemma Fixed.enlarge (ha : M.Fixed s r D I E u a) (hd : D ≤ R) : M.Fixed s r R I E u a :=
  ⟨ha.cont,fun y => (ha.bound y).mono hd,ha.eq⟩

lemma Fixed.reanchor (ha : M.Fixed s r R I E u a) (F : Set ℝ) :
    M.Fixed s r R I F (M.endAt I E F u a) a := by
  refine ⟨ha.cont,ha.bound,?_⟩
  intro y
  rw [ha.eq y,anchored,anchored,endAt]
  abel

lemma endAt_reverse (M : Model d) (I E F : Set ℝ) (u : CField d) (a : Amplitude d) :
    M.endAt I F E (M.endAt I E F u a) a = u := by
  unfold endAt
  abel

lemma Fixed.endAt_initial (ha : M.Fixed s r R I E u a) :
    M.endAt I E (Iic 0) u a = a 0 := (ha.eq 0).symm

lemma Fixed.zero (ha : M.Fixed s r 0 I E u a) : a = 0 := by
  ext1 t
  apply sub_eq_zero.mp
  simp only [Pi.zero_apply,sub_zero]
  exact (hNorm_eq_zero (ha.bound t).1).mp
    (le_antisymm (ha.bound t).2 (hNorm_nonneg _ _ _))

namespace Window
variable (h : M.Window s r C R I)
include h

lemma unique (ha : M.Fixed s r R I E u a) (hb : M.Fixed s r R I E u b) : a = b := by
  ext1 y
  have hh := h.stability ha hb y
  rw [sub_self,norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

lemma endpoint (ha : M.Fixed s r R I E u a) (hu : HBound s r u (R/2)) (F : Set ℝ) :
    HBound s r (M.endAt I E F u a) R := by
  have hi := h.integral ha.cont ha.bound
  exact ((hu.add (hi F)).sub (hi E)).mono (by linarith)

lemma tight (ha : M.Fixed s r R I E u a) (hu : HBound s r u (R/2)) :
    M.Fixed s r (2*hNorm s r u) I E u a := by
  have hh := h.shrink (show 0 ≤ 2*hNorm s r u by have := hNorm_nonneg s r u; positivity)
    (by linarith [hu.2])
  obtain ⟨b,hb⟩ := hh.fixed E (hu.1.bound.mono (by linarith))
  rw [h.unique ha (hb.enlarge (by linarith [hu.2]))]
  exact hb

lemma endpoint_tight (ha : M.Fixed s r R I E u a) (hu : HBound s r u (R/2)) (F : Set ℝ) :
    HBound s r (M.endAt I E F u a) (2*hNorm s r u) := by
  have ht := h.tight ha hu
  exact (h.shrink (ht.bound 0).nonneg (by linarith [hu.2])).endpoint ht
    (hu.1.bound.mono (by linarith)) F

end Window
end FLRW.Model
