import FLRW.Dyadic.Transfer
import FLRW.Linear.EnergyLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-! Tightness from a summable fixed majorant plus a vanishing error. -/
noncomputable section
open Real Filter Topology
namespace FLRW.Dyadic
variable {d : ℕ} {s r a C A B : ℝ} {X : Type*} {l : Filter X} {u : X → CField d}

theorem cost_zero (s r a : ℝ) (hu : Tendsto u l (𝓝 0)) (j : ℕ) :
    Tendsto (fun x => cost s r a (u x) j) l (𝓝 0) := by
  have h : Tendsto (fun x => ‖damp a j (u x)‖) l (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun _ => damp_norm a j _)
      (tendsto_zero_iff_norm_tendsto_zero.mp hu)
  simpa only [cost,part,mul_zero,zero_pow (by decide : 2 ≠ 0)] using
    (h.const_mul (bandWeight s r j)).pow 2

lemma series_limit {f e : X → ℕ → ℝ} {g : ℕ → ℝ}
    (h0 : ∀ x j, 0 ≤ f x j) (hg : ∀ j, 0 ≤ g j) (hs : Summable g)
    (hf : ∀ j, Tendsto (fun x => f x j) l (𝓝 0))
    (he : Tendsto (fun x => ∑' j, e x j) l (𝓝 0))
    (hb : ∀ᶠ x in l, Summable (e x) ∧ ∀ j, 0 ≤ e x j ∧ f x j ≤ g j + e x j) :
    (∀ᶠ x in l, Summable (f x)) ∧ Tendsto (fun x => ∑' j, f x j) l (𝓝 0) := by
  let m (x : X) (j : ℕ) := min (f x j) (g j)
  have hm : Tendsto (fun x => ∑' j, m x j) l (𝓝 0) := by
    have ht (j : ℕ) : Tendsto (fun x => m x j) l (𝓝 0) :=
      squeeze_zero (fun _ => le_min (h0 _ _) (hg _)) (fun _ => min_le_left _ _) (hf j)
    have hbound : ∀ᶠ x in l, ∀ j, ‖m x j‖ ≤ g j := by
      filter_upwards with x j
      rw [Real.norm_of_nonneg (show 0 ≤ m x j from le_min (h0 _ _) (hg _))]
      exact min_le_right _ _
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := m) (g := fun _ => (0:ℝ)) hs ht hbound
  have ht : ∀ᶠ x in l, Summable (f x) ∧
      ∑' j, f x j ≤ (∑' j, m x j) + ∑' j, e x j := by
    filter_upwards [hb] with x hx
    have hh : Summable (m x) := Summable.of_nonneg_of_le
      (fun j => le_min (h0 x j) (hg j)) (fun _ => min_le_right _ _) hs
    have hl (j : ℕ) : f x j ≤ m x j + e x j := by
      unfold m
      rw [← min_add_add_right]
      exact le_min (le_add_of_nonneg_right (hx.2 j).1) (hx.2 j).2
    have hf' := Summable.of_nonneg_of_le (h0 x) hl (hh.add hx.1)
    exact ⟨hf',(hf'.tsum_le_tsum hl (hh.add hx.1)).trans_eq (hh.tsum_add hx.1)⟩
  have hz := hm.add he
  rw [zero_add] at hz
  exact ⟨ht.mono fun _ hx => hx.1,squeeze_zero' (.of_forall fun x => tsum_nonneg (h0 x))
    (ht.mono fun _ hx => hx.2) hz⟩

end FLRW.Dyadic
