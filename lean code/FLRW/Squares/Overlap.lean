import FLRW.Squares.Support

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}

def overlapTriple (n : ℕ) : Finset ℕ := {n+1,n+2,n+3}

lemma freq_pair (j : ℕ) : freq (j+2) = 4*freq j := by
  rw [show j+2 = j+1+1 by omega,freq_succ,freq_succ]
  ring

lemma overlap_close {i j : ℕ}
    (h : freq i / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2*freq i)
    (k : freq j / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2*freq j) : i ≤ j+1 ∧ j ≤ i+1 := by
  constructor
  · by_contra! hn
    have hh := freq_mono (show j+2 ≤ i by omega)
    rw [freq_pair] at hh
    linarith [h.1,k.2]
  by_contra! hn
  have hh := freq_mono (show i+2 ≤ j by omega)
  rw [freq_pair] at hh
  linarith [h.2,k.1]

namespace SquarePartition
variable (P Q : SquarePartition d)

lemma overlap_mass : ∀ᶠ n : ℕ in atTop, ∀ ξ, Q.symbol (n+2) ξ ≠ 0 →
    ∑ i ∈ overlapTriple n, P.symbol i ξ^2 = 1 := by
  obtain ⟨R,hR⟩ := P.low.isCompact.exists_bound_of_continuousOn
    (continuousOn_id : ContinuousOn (fun ξ : Space d => ξ) _)
  have ht : Tendsto freq atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [ht.eventually (eventually_ge_atTop R)] with n hn ξ hξ
  have hx := Q.annulus (n+2) (by omega) (show ξ ∈ tsupport (Q.symbol (n+2)) from
    Classical.byContradiction fun hh => hξ (image_eq_zero_of_notMem_tsupport hh))
  rw [← (P.squares ξ).tsum_eq]
  symm
  apply tsum_eq_sum
  intro i hi
  suffices he : P.symbol i ξ = 0 by simp [he]
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  by_cases hz : i = 0
  · subst i
    have h1 := hx.1
    rw [freq_pair] at h1
    have hh : ‖ξ‖ ≤ R := hR _ hm
    change R ≤ freq n at hn
    linarith [freq_pos n]
  obtain ⟨ha,hb⟩ := overlap_close (P.annulus i (by omega) hm) hx
  apply hi
  simp only [overlapTriple,Finset.mem_insert,Finset.mem_singleton]
  omega

lemma overlap_norm : ∀ᶠ n : ℕ in atTop, ∀ u : CField d,
    ‖Q.project (n+2) u‖ ≤ ‖P.project (n+1) u‖+‖P.project (n+2) u‖+‖P.project (n+3) u‖ := by
  filter_upwards [P.overlap_mass Q] with n hn u
  let v := ∑ i ∈ overlapTriple n, P.project i (P.project i u)
  have he : Q.project (n+2) u = Q.project (n+2) v := by
    apply FT.injective
    apply Lp.ext
    filter_upwards [Q.project_ae (n+2) u,Q.project_ae (n+2) v,
      P.partial_ae (overlapTriple n) u] with ξ hu hv hh
    change FT v ξ = _ at hh
    rw [hu,hv,hh]
    by_cases h : Q.symbol (n+2) ξ = 0
    · simp [h]
    rw [hn ξ h,one_smul]
  rw [he]
  refine (Q.project_norm_le _ _).trans ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum (fun i (_ : i ∈ overlapTriple n) =>
      P.project_norm_le i (P.project i u))).trans_eq ?_))
  simp [overlapTriple,Finset.sum_insert,add_assoc]

end SquarePartition
end FLRW
