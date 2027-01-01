import FLRW.Dyadic.Limit

noncomputable section
open Real Filter Topology
namespace FLRW.Dyadic
variable {d : ℕ} {s r a C A B : ℝ} {X : Type*} {l : Filter X}
  {u v : CField d} {U V : X → CField d}

lemma cost_dom {j : ℕ} (h : ‖damp a j v‖ ≤ C * ‖damp a j u‖) :
    cost s r a v j ≤ C^2 * cost s r a u j := by
  rw [cost,cost,← mul_pow]
  refine pow_le_pow_left₀ (part_nn _ _ _ _ _) ?_ _
  rw [part,part,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (bandWeight_pos _ _ _).le

theorem Bounds.zero (h : Bounds d s r a A B) (hi : ∀ᶠ x in l, InH s r (U x))
    (ht : Tendsto (fun x => hNorm s r (U x)) l (𝓝 0)) :
    Tendsto (fun x => ∑' j, cost s r a (U x) j) l (𝓝 0) := by
  have ht' := (ht.pow 2).const_mul A
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht'
  exact squeeze_zero' (.of_forall fun _ => tsum_nonneg (cost_nn _ _ _ _))
    (hi.mono fun _ hx => (h.up _ hx).2) ht'

theorem Bounds.limit (h : Bounds d s r a A B) (hu : InH s r u)
    (hi : ∀ᶠ x in l, InH s r (U x)) (ht : Tendsto (fun x => hNorm s r (U x-u)) l (𝓝 0))
    (hv : Tendsto V l (𝓝 v))
    (hf : ∀ j, ‖damp a j v‖ ≤ C * ‖damp a j u‖)
    (hg : ∀ᶠ x in l, ∀ j, ‖damp a j (V x)‖ ≤ C * ‖damp a j (U x)‖) :
    Tendsto (fun x => hNorm s r (V x-v)) l (𝓝 0) := by
  let g (j : ℕ) := (6*C^2) * cost s r a u j
  let e (x : X) (j : ℕ) := (4*C^2) * cost s r a (U x-u) j
  have hi' : ∀ᶠ x in l, InH s r (U x-u) := hi.mono fun _ hx => hx.sub hu
  have he : Tendsto (fun x => ∑' j, e x j) l (𝓝 0) := by
    have he' := (h.zero hi' ht).const_mul (4*C^2)
    rw [mul_zero] at he'
    exact he'.congr' (.of_forall fun x => (tsum_mul_left (a := (4*C^2))).symm)
  have hb : ∀ᶠ x in l, Summable (e x) ∧ ∀ j, 0 ≤ e x j ∧
      cost s r a (V x-v) j ≤ g j + e x j := by
    filter_upwards [hi',hg] with x hx h'
    refine ⟨(h.up _ hx).1.mul_left _,fun j => ⟨mul_nonneg (by positivity) (cost_nn _ _ _ _ _),?_⟩⟩
    unfold g e
    have h1 := cost_dom (s := s) (r := r) (hf j)
    have h2 := cost_dom (s := s) (r := r) (h' j)
    have h3 := mul_le_mul_of_nonneg_left (cost_self s r a (U x) u j) (sq_nonneg C)
    linarith [cost_sub s r a (V x) v j]
  have hl := series_limit (fun x => cost_nn _ _ _ (V x-v))
    (show ∀ j, 0 ≤ g j from fun j => mul_nonneg (by positivity) (cost_nn _ _ _ _ _))
    ((h.up _ hu).1.mul_left _) (cost_zero _ _ _ (tendsto_sub_nhds_zero_iff.mpr hv)) he hb
  have hh := hl.2.const_mul B
  rw [mul_zero] at hh
  exact tendsto_scaled_sq_zero (.of_forall fun _ => hNorm_nonneg _ _ _)
    (hl.1.mono fun _ hx => (h.down _ hx).2) hh

end FLRW.Dyadic
