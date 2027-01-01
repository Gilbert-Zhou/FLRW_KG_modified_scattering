import FLRW.Moving.Dominated

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}

def FieldLimit (s r : ℝ) (X : Amplitude d) : Prop :=
  (∀ y ≥ (0:ℝ), InH s r (X y)) ∧ Tendsto (fun y => hNorm s r (X y)) atTop (𝓝 0)

theorem field_limit {X : Amplitude d} (hη : 0 < η) (hi : InH s r (a 0)) (hd : 0 ≤ δ)
    (hA : 0 < A) (hc : 0 < c) (hk : 0 < K) (ha : s+η ≤ c*A)
    (hn : ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ {y}, y ∈ Icc 0 (bandEnd A j) →
      ‖P.project j (X y)‖ ≤ C*logScale j*M.bandSize P s η δ a j)
    (hf : ∀ {y : ℝ}, 0 ≤ y → ‖X y‖ ≤ K*exp (-c*y)) :
    FieldLimit s (r-1) X := by
  obtain ⟨C,hC,hn'⟩ := hn
  have hb := band_limit (X:=fun y => bands P (X y)) hη hi hd hA logScale_one
    (bandWeight_prev s r) hc hk ha hC hn' (fun {y j} hy =>
      (P.project_norm_le j _).trans (hf ((bandEnd_nn hA.le _).trans hy)))
  obtain ⟨D,hD⟩ := P.weights s (r-1)
  have ht := ((exp_tail hc K).add hb.2).const_mul (2*D)
  rw [zero_add,mul_zero] at ht
  refine ⟨fun y hy => P.plancherel.mpr (hb.1 y hy),
    squeeze_zero' (.of_forall fun _ => hNorm_nonneg _ _ _) ?_ ht⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  exact (hD.h_bound (hb.1 y hy)).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hf hy) le_rfl) (mul_pos two_pos hD.pos).le)

namespace ComparisonData
variable (q : M.ComparisonData P s b η U)

theorem moving_limit (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hη : 0 < η) (hi : InH s r (a 0)) :
    (∀ y ≥ (0:ℝ), BandFinite s r (M.movingB P a y-M.B P W)) ∧
    Tendsto (fun y => bandNorm s r (M.movingB P a y-M.B P W)) atTop (𝓝 0) := by
  obtain ⟨C,hc,hn⟩ := q.near_E h hs hη
  obtain ⟨c,K,hc',hk,ha,hf⟩ := q.far_E h hη
  refine band_limit (M:=M) (P:=P) (Q:=fun _ => 1) hη hi h.nonneg q.Apos
    (fun _ => le_rfl) (fun _ => mul_one _) hc' hk ha hc ?_ hf
  intro j hj y hy
  rw [mul_one]
  exact hn hj hy

theorem profile_limit (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hη : 0 < η) (hi : InH s r (a 0)) :
    FieldLimit s (r-1) (fun y => M.R (-y) (a y)-W) := by
  obtain ⟨c,K,hc,hk,ha,hf⟩ := q.rotating_errors h hη
  refine field_limit hη hi h.nonneg q.Apos hc hk ha (q.near_F h hs hη) ?_
  intro y hy
  simpa only [zero_sub,M.R_zero] using hf hy (left_mem_Icc.mpr hy)

theorem difference_limit (h : M.LowBounds b U δ a W) (hs : δ ≤ q.size)
    (hη : 0 < η) (hi : InH s r (a 0)) :
    FieldLimit s (r-1) (fun y => a y-M.R y W) := by
  obtain ⟨c,K,hc,hk,ha,hf⟩ := q.rotating_errors h hη
  refine field_limit hη hi h.nonneg q.Apos hc hk ha (q.near_G h hs hη) ?_
  intro y hy
  simpa only [sub_self,M.R_zero] using hf hy (right_mem_Icc.mpr hy)

end ComparisonData
end FLRW.Model
