import FLRW.Moving.Far
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d}

variable {x R : ℝ}
variable {X : ℝ → ℕ → CField d} {Q : ℕ → ℝ} {r' : ℝ}

lemma major_moving (_hA : 0 < A) (hd : 0 ≤ δ)
    (hq : ∀ j, 1 ≤ Q j) (hw : ∀ j, bandWeight s r' j*Q j = bandWeight s r j)
    (hc : 0 < c) (hk : 0 < K) (ha : s+η ≤ c*A) (hC : 0 < C)
    (hn : ∀ {j : ℕ}, 1 ≤ j → ∀ {y}, y ∈ Icc 0 (bandEnd A j) →
      ‖X y j‖ ≤ C*Q j*M.bandSize P s η δ a j)
    (hf : ∀ {y : ℝ} {j : ℕ}, bandEnd A j ≤ y → ‖X y j‖ ≤ K*exp (-c*y)) (hy : 0 ≤ y) :
    BandMajor s r' r η r C (C*δ^M.p+K) (X y) (bands P (a 0)) := by
  intro j hj
  have hg := M.bandSize_nn P s η hd a j
  have hq' := zero_lt_one.trans_le (hq j)
  have hp := freq_pos j
  have hx : ‖X y j‖ ≤ Q j*(C*M.bandSize P s η δ a j+K*freq j^(-(s+η))) := by
    rcases le_total y (bandEnd A j) with ht|ht
    · rw [mul_add,← mul_assoc,mul_comm (Q j) C]
      exact (hn hj ⟨hy,ht⟩).trans (le_add_of_nonneg_right (by positivity))
    refine (hf ht).trans ?_
    refine (mul_le_mul_of_nonneg_left (damp_band hc ha ht) hk.le).trans ?_
    exact (le_add_of_nonneg_left (mul_nonneg hC.le hg)).trans
      (le_mul_of_one_le_left (by positivity) (hq j))
  rw [bandValue,bandValue,bands,← weighted_margin s η r j]
  refine (mul_le_mul_of_nonneg_left hx (bandWeight_pos _ _ _).le).trans_eq ?_
  rw [← mul_assoc,hw,bandSize,bandTail]
  ring

theorem band_limit (hη : 0 < η) (hi : InH s r (a 0)) (hd : 0 ≤ δ)
    (hA : 0 < A) (hq : ∀ j, 1 ≤ Q j) (hw : ∀ j, bandWeight s r' j*Q j = bandWeight s r j)
    (hc : 0 < c) (hk : 0 < K) (ha : s+η ≤ c*A) (hC : 0 < C)
    (hn : ∀ {j : ℕ}, 1 ≤ j → ∀ {y}, y ∈ Icc 0 (bandEnd A j) →
      ‖X y j‖ ≤ C*Q j*M.bandSize P s η δ a j)
    (hf : ∀ {y : ℝ} {j : ℕ}, bandEnd A j ≤ y → ‖X y j‖ ≤ K*exp (-c*y)) :
    (∀ y ≥ (0:ℝ), BandFinite s r' (X y)) ∧ Tendsto (fun y => bandNorm s r' (X y)) atTop (𝓝 0) := by
  have hv := P.plancherel.mp hi
  have hh {y : ℝ} (hy : 0 ≤ y) := major_moving hA hd hq hw hc hk ha hC hn hf hy
  refine ⟨fun y hy => (hh hy).finite hη hv,?_⟩
  have h1 (n : ℕ) : Tendsto (fun y => ‖X y (n+1)‖) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (bandEnd A (n+1))).mono fun _ hy => hf hy) (exp_tail hc K)
  have h2 (n : ℕ) : Tendsto (fun y => bandTerm s r' (X y) n) atTop (𝓝 0) := by
    simpa only [bandTerm,zero_pow (by decide : 2 ≠ 0),mul_zero] using
      ((h1 n).pow 2).const_mul (bandWeight s r' (n+1)^2)
  have hs := (Summable.mul_left (2*C^2) hv).add
    ((margin_sum hη r).mul_left (2*(C*δ^M.p+K)^2))
  have hu : Tendsto (fun y => ∑' n, bandTerm s r' (X y) n) atTop (𝓝 0) := by
    have ht := tendsto_tsum_of_dominated_convergence (f := fun y => bandTerm s r' (X y))
      (g := fun _ => (0:ℝ)) hs h2 (by
        filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy n
        rw [Real.norm_of_nonneg (bandTerm_nonneg _ _ _ _)]
        exact (hh hy).sq_le n)
    simpa only [tsum_zero] using ht
  simpa only [bandNorm,sqrt_zero] using hu.sqrt

end FLRW.Model
