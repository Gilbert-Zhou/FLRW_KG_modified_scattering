import FLRW.Composition.Dilation
import FLRW.Admissible

noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
open Smoothing Taylor Radial
variable {d : ℕ} {S K Y B γ A k : ℝ} {u : CField d}
  {F G : ℂ → ℂ} {D : ℂ → Der}

lemma Taylor.Jet.dilate (h : Jet γ K Y F D) (ho : Orders S γ)
    (ha : 0 < A) (hb : 0 ≤ B) (he : ∀ z, G (A • z) = (A*B) • F z)
    (hu : InH S 0 u) (hf : u ∈ ball d A) :
    ∃ v, Acts G u v ∧ HBound S 0 v (unitCost d S γ K * B * Y^S * hNorm S 0 u) := by
  have hi := (inv_pos.mpr ha).le
  obtain ⟨v,hv,hv'⟩ := h.tame ho (hu.bound.stretch hi).1 (ball_unit hf ha)
  refine ⟨_,hv.unscale ha he,(hv'.stretch (mul_nonneg ha.le hb)).mono (le_of_eq ?_)⟩
  rw [hNorm_stretch hu hi]
  field_simp

lemma zero_acts (F : ℂ → ℂ) (hF : F 0 = 0) (d : ℕ) : Acts F (0 : CField d) 0 := by
  unfold Acts
  filter_upwards with x
  simp [hF]

def PowerTame (d : ℕ) (S k C : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ (u : CField d) (A : ℝ), 0 ≤ A → InH S 0 u → u ∈ ball d A →
    ∃ v, Acts F u v ∧ HBound S 0 v (C * A^k * hNorm S 0 u)

lemma Taylor.Jet.power (h : Jet γ K 1 F D) (ho : Orders S γ) (d : ℕ)
    (he : ∀ A : ℝ, 0 < A → ∀ z, F (A • z) = (A * A^k) • F z) :
    PowerTame d S k (unitCost d S γ K) F := by
  intro u A ha hu hf
  rcases ha.eq_or_lt with rfl | hp
  · have hz := norm_le_zero_iff.mp (by simpa using h.size 0 (by simp))
    have h0 := ball_zero hf
    subst u
    exact ⟨0,zero_acts F hz d,inH_zero _ _,by simp⟩
  simpa only [one_rpow,mul_one] using h.dilate ho hp (rpow_nonneg hp.le k) (he A hp) hu hf

namespace Model
variable (M : Model d)

def CompOrder (S : ℝ) : Prop := 1 < S ∧ S < min (5/2) (M.p+1/2)

theorem Regular.comp (hs : M.Regular S) : M.CompOrder S := ⟨hs.one_lt M,hs.2⟩

theorem CompOrder.orders (hs : M.CompOrder S) :
    ∃ γ, Taylor.Orders S γ ∧ γ < M.k :=
  orders_exist M.k_pos hs.1 (lt_min_iff.mp hs.2).1
    (by unfold k; linarith [(lt_min_iff.mp hs.2).2])

theorem polar_tame (hs : M.CompOrder S) :
    ∃ C, 0 ≤ C ∧ PowerTame d S M.k C M.polarPower := by
  obtain ⟨γ,ho,hk⟩ := hs.orders M
  obtain ⟨K,hK⟩ := power_jet M ho.pos ho.small.le hk.le
  exact ⟨_,unitCost_nn _ _ _ _,hK.power ho d (fun _ => power_dilate M)⟩

theorem magnitude_tame (hs : M.CompOrder S) :
    ∃ C, 0 ≤ C ∧ PowerTame d S M.k C M.magnitude := by
  obtain ⟨γ,ho,hk⟩ := hs.orders M
  obtain ⟨K,hK⟩ := magnitude_jet M ho.pos ho.small.le hk.le
  exact ⟨_,unitCost_nn _ _ _ _,hK.power ho d (fun _ => M.magnitude_dilate)⟩

end Model
end FLRW
