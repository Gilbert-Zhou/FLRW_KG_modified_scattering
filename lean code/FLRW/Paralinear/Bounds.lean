import FLRW.Paralinear.Polynomial

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {C L H τ θ b γ : ℝ} {u v : CField d}

namespace Model
variable {M : Model d} {s b₁ S ζ η A Z K D δ X : ℝ} {j : ℕ} {P : SquarePartition d}

def bandError (M : Model d) (s η K δ X : ℝ) (j : ℕ) :=
  K * δ^M.p * X^M.paraOrder * freq j^(-(s+4*η))

structure BandBounds (M : Model d) (P : SquarePartition d) (s b η A D K : ℝ) : Prop where
  pos : 0 < K
  power : ∀ {j : ℕ}, 1 ≤ j → ∀ {δ X : ℝ}, 0 ≤ δ → δ ≤ D → 1 ≤ X →
    ∀ {x : RField d}, HBound b 0 (complexify x) (A*δ*X^3) →
      ‖P.project j (complexify (M.powerField x)) -
        df M.powerD (complexify x) (P.project j (complexify x))‖ ≤ M.bandError s η K δ X j
  mag : ∀ {j : ℕ}, 1 ≤ j → ∀ {δ X : ℝ}, 0 ≤ δ → δ ≤ D → 1 ≤ X →
    ∀ {u v : CField d}, HBound b 0 u (A*δ*X^3) → Acts M.magnitude u v →
      ‖P.project j v - df M.magnitudeD u (P.project j u)‖ ≤ M.bandError s η K δ X j
  rot : ∀ {j : ℕ}, 1 ≤ j → ∀ {δ X : ℝ}, 0 ≤ δ → δ ≤ D → 1 ≤ X →
    ∀ {u : CField d}, HBound b 0 u (A*δ*X^3) → ∀ {t : ℝ}, |t| ≤ X →
      ‖P.project j (M.R t u) - df (M.phaseD t) u (P.project j u)‖ ≤ M.bandError s η K δ X j

lemma bandError_mono (M : Model d) (s η : ℝ) (hd : 0 ≤ δ) (hX : 1 ≤ X)
    (j : ℕ) (h : C ≤ K) : M.bandError s η C δ X j ≤ M.bandError s η K δ X j := by
  have hx := zero_lt_one.trans_le hX
  have hn := freq_pos j
  unfold bandError
  gcongr

theorem BandParameters.paralinear (h : M.BandParameters s b₁ b S γ ζ η)
    (P : SquarePartition d) (ha : 0 < A) (hd : 0 ≤ D) :
    ∃ K, M.BandBounds P s b η A D K := by
  obtain ⟨B,hb,hB⟩ := h.N_estimate P
  obtain ⟨C,hc,hC⟩ := h.magnitude_estimate P
  obtain ⟨E,he,hE⟩ := h.rotation_estimate P
  let R := bandScale d b
  have hr : 0 < R := bandScale_pos
  let V := E*(1+(R*A*D)^M.k)^3*A^M.p
  have hv : 0 < V := by unfold V; positivity
  let K := max (B*A^M.p) (max (C*A^M.p) V)
  refine ⟨K,lt_of_lt_of_le (mul_pos hb (rpow_pos_of_pos ha _)) (le_max_left _ _),?_,?_,?_⟩
  · intro j hj δ X hδ _ hX x hx
    refine (hB hj hx).trans (le_trans ?_ (M.bandError_mono s η hδ hX j (le_max_left _ _)))
    exact mul_le_mul_of_nonneg_right (M.para_power hX ha.le hδ hb.le) (rpow_nonneg (freq_pos _).le _)
  · intro j hj δ X hδ _ hX u v hu hact
    have h' : C*A^M.p ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    refine (hC hj hu hact).trans (le_trans ?_ (M.bandError_mono s η hδ hX j h'))
    exact mul_le_mul_of_nonneg_right (M.para_power hX ha.le hδ hc.le) (rpow_nonneg (freq_pos _).le _)
  · intro j hj δ X hδ hD hX u hu t ht
    have h' : V ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    refine (hE hj t hu).trans (le_trans ?_ (M.bandError_mono s η hδ hX j h'))
    exact mul_le_mul_of_nonneg_right (M.para_rot ht hX ha.le hδ hD hr.le he.le)
      (rpow_nonneg (freq_pos _).le _)

end Model
end FLRW
