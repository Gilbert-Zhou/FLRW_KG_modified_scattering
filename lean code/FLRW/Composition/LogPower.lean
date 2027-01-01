import FLRW.Composition.Continuity
import FLRW.Bands

/-! Concrete nonlinearities from (2.6), (1.12). -/
noncomputable section
open Real Filter Set Topology MeasureTheory
namespace FLRW.Model
open Smoothing
variable {d : ℕ} {s r A : ℝ} {u : RField d} {W : CField d} (M : Model d)
  {X : Type*} {l : Filter X} {U : X → RField d}

theorem power_log (hs : M.CompOrder s) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : RField d) (A : ℝ), Bounded u → supNorm u ≤ A →
      InH s r (complexify u) →
      HBound s r (complexify (M.powerField u)) (C * A^M.k * hNorm s r (complexify u)) := by
  obtain ⟨C,hc,hC⟩ := M.polar_law.log_bound hs r
  exact ⟨C,hc,fun u _ hu ha hi =>
    hC _ ((supNorm_nonneg u).trans ha) _ _ hi
      (hu.complexify.1.in_ball (hu.complexify.2.trans ha)) (M.power_acts hu)⟩

theorem power_limit_ball (hs : M.CompOrder s)
    (ht : HTendsto s r (fun x => complexify (U x)) l (complexify u))
    (hu : Bounded u) (ha : supNorm u ≤ A)
    (he : ∀ᶠ x in l, Bounded (U x) ∧ supNorm (U x) ≤ A) :
    HTendsto s r (fun x => complexify (M.powerField (U x))) l (complexify (M.powerField u)) := by
  apply M.polar_law.limit hs ((supNorm_nonneg u).trans ha) ht
    (hu.complexify.1.in_ball (hu.complexify.2.trans ha)) (M.power_acts hu)
  filter_upwards [he] with x hx
  exact ⟨hx.1.complexify.1.in_ball (hx.1.complexify.2.trans hx.2),M.power_acts hx.1⟩

theorem power_limit (hs : M.Regular s)
    (ht : HTendsto s r (fun x => complexify (U x)) l (complexify u)) :
    HTendsto s r (fun x => complexify (M.powerField (U x))) l (complexify (M.powerField u)) := by
  obtain ⟨A,_,hb,ha,he⟩ := ht.bounded hs.1
  obtain ⟨hu,hh⟩ := hb.of_complexify
  apply M.power_limit_ball (hs.comp M) ht hu (hh.trans ha)
  filter_upwards [he] with x hx
  exact ⟨hx.1.of_complexify.1,hx.1.of_complexify.2.trans hx.2⟩

theorem magnitude_log (hs : M.CompOrder s) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : CField d) (A : ℝ), Bounded u → supNorm u ≤ A → InH s r u →
      ∃ v, Acts M.magnitude u v ∧ HBound s r v (C * A^M.k * hNorm s r u) := by
  obtain ⟨C,hc,hC⟩ := M.magnitude_law.log_bound hs r
  refine ⟨C,hc,?_⟩
  intro u A hu ha hi
  have hp := (supNorm_nonneg u).trans ha
  obtain ⟨v,hv⟩ := M.magnitude_law.acts hp (hu.in_ball ha)
  exact ⟨v,hv,hC A hp _ _ hi (hu.in_ball ha) hv⟩

theorem powerIn_of_h (hs : M.CompOrder s) (hu : Bounded W) (hi : InH s r W) :
    M.PowerIn s r W := by
  obtain ⟨_,_,h⟩ := M.magnitude_log hs r
  obtain ⟨v,hv,hb⟩ := h _ _ hu le_rfl hi
  exact ⟨v,hb.1,hv⟩

end FLRW.Model
