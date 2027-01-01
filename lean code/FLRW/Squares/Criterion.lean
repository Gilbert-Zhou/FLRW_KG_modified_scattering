import FLRW.Squares.Truncate

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}

namespace Squares
variable {f g e : ℕ → ℝ} {F G : ℕ → ℕ → ℝ} {X : Type*} {l : Filter X}
variable {E : Type*} [NormedAddCommGroup E] {V : ℕ → ℕ → E} {v : ℕ → E}

def energy (v : ℕ → E) (j : ℕ) := ‖v j‖^2

lemma energy_sub (v w : ℕ → E) (j : ℕ) :
    energy (v-w) j ≤ 2 * (energy v j + energy w j) := by
  unfold energy
  rw [Pi.sub_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖v j‖-‖w j‖)]

lemma summable_sub {w : ℕ → E} (h : Summable (energy v)) (k : Summable (energy w)) :
    Summable (energy (v-w)) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (energy_sub _ _)
    ((h.add k).mul_left 2)

lemma Tight.sub (h : Tight (fun n => energy (V n))) (k : Summable (energy v)) :
    Tight (fun n => energy (V n-v)) :=
  h.plus_error (fun _ _ => sq_nonneg _) k (fun _ => sq_nonneg _) zero_le_two
    (fun n => energy_sub (V n) v)

lemma of_coords (h : Tight (fun n => energy (V n)))
    (ht : ∀ j, Tendsto (fun n => V n j) atTop (𝓝 (v j))) :
    Summable (energy v) ∧ Tendsto (fun n => ∑' j, energy (V n-v) j) atTop (𝓝 0) := by
  have k : Summable (energy v) := h.limit (fun j => (ht j).norm.pow 2)
  refine ⟨k,(h.sub k).zero fun j => ?_⟩
  simpa only [energy,Pi.sub_apply,zero_pow (by decide : 2 ≠ 0)] using
    (tendsto_iff_norm_sub_tendsto_zero.mp (ht j)).pow 2

theorem criterion (h : ∀ n, Summable (energy (V n))) (k : Summable (energy v)) :
    Tendsto (fun n => ∑' j, energy (V n-v) j) atTop (𝓝 0) ↔
      (∀ j, Tendsto (fun n => V n j) atTop (𝓝 (v j))) ∧ Tight (fun n => energy (V n)) := by
  refine ⟨fun ht => ?_,fun ⟨hc,hb⟩ => (of_coords hb hc).2⟩
  have he (n) := summable_sub (h n) k
  have hh := Tight.small (fun _ _ => sq_nonneg _) he ht
  constructor
  · intro j
    have hz : Tendsto (fun n => energy (V n-v) j) atTop (𝓝 0) :=
      squeeze_zero (fun n => sq_nonneg _) (fun n => (he n).le_tsum j (fun _ _ => sq_nonneg _)) ht
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [energy,Pi.sub_apply,sqrt_sq (norm_nonneg _),sqrt_zero] using hz.sqrt
  refine hh.plus_error (fun _ _ => sq_nonneg _) k (fun _ => sq_nonneg _) zero_le_two ?_
  intro n j
  unfold energy
  simp only [Pi.sub_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (V n j) (v j)) 2).trans ?_
  nlinarith [sq_nonneg (‖V n j-v j‖-‖v j‖)]

end Squares
end FLRW
