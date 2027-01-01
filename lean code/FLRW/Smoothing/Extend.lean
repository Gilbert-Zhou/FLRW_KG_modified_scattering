import FLRW.Smoothing.Acts

noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW
open Smoothing
variable {d : ℕ} {u : CField d} {A : ℝ}

lemma Smoothing.regular_le (hu : u ∈ ball d A) (ha : 0 ≤ A) (n : ℕ) (x : Space d) :
    ‖representative (regular n u) x‖ ≤ A := by
  have hn : regular n u ∈ ball d A := heat_ball hu _
  obtain ⟨hb,hl⟩ := bounded_of_ae (u := regular n u) hn ha
  exact ((regular_smooth n u).rep.norm_le hb x).trans hl

namespace Taylor
variable {S s γ L K Y C Z : ℝ} {F : ℂ → ℂ} {D : ℂ → Der}

theorem Jet.tame (h : Jet γ K Y F D) (ho : Orders S γ)
    (hu : InH S 0 u) (hf : u ∈ ball d 1) :
    ∃ v, Acts F u v ∧ HBound S 0 v (unitCost d S γ K * (Y^S * hNorm S 0 u)) := by
  have hs := regular_le hf zero_le_one
  apply h.extend hf hs
  intro n
  have ha := regular_bound hu n
  obtain ⟨v,hv,hb⟩ := h.unit_bound ho (regular_smooth n u) ha.1 (hs n)
  exact ⟨v,hv,hb.mono (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha.2 (rpow_nonneg h.scale_pos.le _)) (unitCost_nn _ _ _ _))⟩

theorem Jet.scaled (h : Jet γ K Y F D) (ho : Orders S γ)
    (hu : InH S 0 u) (hf : u ∈ ball d 1)
    (hl : HBound s 0 u L) (h0 : strictOrder d S 0 < s) (ha : strictOrder d S (S-(1+γ)) < s)
    (hz : ‖u‖ ≤ Z) (hs : Y^(2*S) ≤ Z^2)
    (h1 : Y^2 * hNorm S 0 u^2 ≤ Z^2) (h2 : Y^S * hNorm S 0 u^2 ≤ Z^2) :
    ∃ v, Acts F u v ∧ HBound S 0 v (scaledCost d S s γ K L * Z) := by
  have hh := regular_le hf zero_le_one
  apply h.extend hf hh
  intro n
  have ht := regular_bound hu n
  have hb := pow_le_pow_left₀ (hNorm_nonneg _ _ _) ht.2 2
  exact h.scaled_bound ho (regular_smooth n u) ht.1 (hh n)
    ((regular_bound hl.1 n).mono hl.2) h0 ha ((heat_norm _ u).trans hz) hs
    ((mul_le_mul_of_nonneg_left hb (sq_nonneg Y)).trans h1)
    ((mul_le_mul_of_nonneg_left hb (rpow_nonneg h.scale_pos.le _)).trans h2)

end Taylor
end FLRW
