import FLRW.Short.Endpoint
import FLRW.Analysis.Near

noncomputable section
open Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r C R : ℝ} {a : Amplitude d} {u v : CField d}
  {E F : Set ℝ}

open Classical in
def shortPath (M : Model d) (s r R : ℝ) (E : Set ℝ) (u : CField d) : Amplitude d :=
  if h : ∃ a, M.Fixed s r R forwardTime E u a then h.choose else 0

def shortMap (M : Model d) (s r R : ℝ) (E F : Set ℝ) (u : CField d) : CField d :=
  M.endAt forwardTime E F u (M.shortPath s r R E u)

namespace Window
variable (h : M.Window s r C R forwardTime)
include h

lemma short (hu : HBound s r u (R/2)) (E : Set ℝ) :
    M.Fixed s r R forwardTime E u (M.shortPath s r R E u) := by
  rw [shortPath,dite_eq_left (h.fixed E hu)]
  exact (h.fixed E hu).choose_spec

lemma short_bound (hu : HBound s r u (R/2)) (E F : Set ℝ) :
    HBound s r (M.shortMap s r R E F u) (2*hNorm s r u) :=
  h.endpoint_tight (h.short hu E) hu F

lemma inverse (hu : HBound s r u (R/2)) (hv : HBound s r (M.shortMap s r R E F u) (R/2)) :
    M.shortMap s r R F E (M.shortMap s r R E F u) = u := by
  have he := h.unique (h.short hv F) ((h.short hu E).reanchor F)
  rw [shortMap,he,shortMap,endAt_reverse]

theorem short_limit {X : Type*} {L : Filter X} [L.IsCountablyGenerated] {U : X → CField d}
    (hu : HBound s r u (R/2)) (E F : Set ℝ)
    (hU : ∀ᶠ n in L, HBound s r (U n) (R/2)) (ht : HTendsto s r U L u) :
    HTendsto s r (fun n => M.shortMap s r R E F (U n)) L (M.shortMap s r R E F u) := by
  let A := fun n => M.shortPath s r R E (U n)
  have ha : ∀ᶠ n in L, M.Fixed s r R forwardTime E (U n) (A n) :=
    hU.mono fun _ hn => h.short hn E
  have hb := h.short hu E
  have hh := ht.tends.add ((h.variation_tends ordConnected_Ici hb ha ht).const_mul 2)
  rw [mul_zero,add_zero] at hh
  refine ⟨(h.short_bound hu E F).1,hU.mono (fun _ hn => (h.short_bound hn E F).1),
    squeeze_zero' (.of_forall fun _ => hNorm_nonneg _ _ _) ?_ hh⟩
  filter_upwards [ha,hU] with n hn hx
  have hi := (h.strong hn.cont hn.bound).diffBound (h.strong hb.cont hb.bound)
  dsimp only [shortMap,endAt]
  rw [show ∀ X Y A B : CField d, U n+X-A-(u+Y-B) = U n-u+(X-Y)-(A-B) from
    fun _ _ _ _ => by abel]
  refine ((((hx.1.sub hu.1).bound.add (hi F)).sub (hi E)).2).trans ?_
  unfold variation
  exact le_of_eq (by ring)

end Window
end FLRW.Model
