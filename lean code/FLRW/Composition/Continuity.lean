import FLRW.Composition.PowerLaw

noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW
open Smoothing FLRW.Dyadic
variable {d : ℕ} {a s r A C : ℝ} {u v : CField d} {F : ℂ → ℂ} {M : Model d}
  {X : Type*} {l : Filter X} {U V : X → CField d}

lemma Dyadic.Damped.limit (hs : 0 < s) (ha : s < a) (hc : 0 ≤ C)
    (hu : HTendsto s r U l u) (hv : Tendsto V l (𝓝 v))
    (hh : Damped a C u v) (he : ∀ᶠ x in l, Damped a C (U x) (V x)) :
    HTendsto s r V l v := by
  obtain ⟨P,Q,h⟩ := bounds d hs ha r
  exact ⟨(h.transfer hu.atLimit hc hh).1,(hu.near.and he).mono fun _ hx =>
    (h.transfer hx.1 hc hx.2).1,h.limit hu.atLimit hu.near hu.tends hv hh he⟩

namespace PowerLaw

theorem log_bound (h : PowerLaw M F) (hs : M.CompOrder s) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A, 0 ≤ A → ∀ u v : CField d,
      InH s r u → u ∈ ball d A → Acts F u v →
      HBound s r v (C*A^M.k*hNorm s r u) := by
  obtain ⟨a,ha,ho,ha'⟩ := hs.higher
  obtain ⟨C,hc,hC⟩ := h.damped ho ha'
  obtain ⟨P,Q,hb⟩ := bounds d (zero_lt_one.trans hs.1) ha r
  have hp := hb.pos
  have hq := hb.pos'
  refine ⟨√(Q*P)*C,by positivity,?_⟩
  intro A hA u v hu he hv
  refine (hb.transfer hu (by positivity : 0 ≤ C*A^M.k) (hC _ hA _ _ he hv)).mono ?_
  exact le_of_eq (by ring)

theorem limit (h : PowerLaw M F) (hs : M.CompOrder s) (ha : 0 ≤ A)
    (hu : HTendsto s r U l u) (hb : u ∈ ball d A) (hv : Acts F u v)
    (he : ∀ᶠ x in l, U x ∈ ball d A ∧ Acts F (U x) (V x)) :
    HTendsto s r V l v := by
  obtain ⟨a,ha',ho,ha4⟩ := hs.higher
  obtain ⟨C,hc,hC⟩ := h.damped ho ha4
  have hp := zero_lt_one.trans hs.1
  have ht : Tendsto V l (𝓝 v) := by
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (hu.L2 hp)).const_mul (M.p*A^M.k)
    rw [mul_zero] at ht
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (he.mono fun x hx => (h.lip A).norm hx.1 hb hx.2 hv) ht)
  exact Damped.limit hp ha' (by positivity : 0 ≤ C*A^M.k) hu ht (hC A ha u v hb hv)
    (he.mono fun _ hx => hC A ha _ _ hx.1 hx.2)

end PowerLaw
end FLRW
