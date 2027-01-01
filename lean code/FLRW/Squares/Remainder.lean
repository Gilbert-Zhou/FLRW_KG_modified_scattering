import FLRW.Squares.Major

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}
variable {U V W : ℕ → CField d} {F : ℕ → ℕ → CField d} {X : Type*} {l : Filter X}
variable {η q p : ℝ}

/-- All estimates start at n+1. -/
lemma margin_tail (hη : 0 < η) (p : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N, Squares.tail (marginSq η p) N ≤ K*freq N^(-η) := by
  obtain ⟨C,hc,h⟩ := margin_bound hη p
  let z := (2:ℝ)^(-η)
  have hz : 0 < z := by unfold z; positivity
  have hz1 : z < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hη)
  have hh := summable_geometric_of_lt_one hz.le hz1
  have h1 := sub_pos.mpr hz1
  refine ⟨C*z*(1-z)⁻¹,by positivity,?_⟩
  intro N
  rw [freq_rpow,Squares.tail]
  refine (((summable_nat_add_iff N).mpr (margin_sum hη p)).tsum_le_tsum
    (g:=fun n => (C*z*z^N)*(z^n)) ?_ (hh.mul_left _)).trans_eq ?_
  · intro n
    refine (h (n+N)).trans_eq ?_
    rw [freq_rpow,pow_succ,pow_add]
    unfold z
    ring
  rw [tsum_mul_left,tsum_geometric_of_lt_one hz.le hz1]
  unfold z
  ring

lemma root_pair {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : z ≤ 2*x^2+2*y^2) :
    √z ≤ 2*x+2*y :=
  Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg x,sq_nonneg y]⟩

def marginNorm (η p : ℝ) := Real.sqrt (∑' n, marginSq η p n)

lemma BandMajor.norm (h : BandMajor s r q η p C D U V) (hη : 0 < η)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hv : BandFinite s q V) :
    bandNorm s r U ≤ 2*C*bandNorm s q V+2*D*marginNorm η p := by
  have hn := h.norm_sq hη hv
  have hb := bandNorm_nonneg s q V
  have he : marginNorm η p ^ 2 = ∑' n, marginSq η p n :=
    Real.sq_sqrt (tsum_nonneg (marginSq_nn _ _))
  rw [← he] at hn
  have hm : 0 ≤ marginNorm η p := Real.sqrt_nonneg _
  have hh := root_pair (mul_nonneg hc hb) (mul_nonneg hd hm)
    (show bandNorm s r U^2 ≤ _ by linarith only [hn])
  rwa [sqrt_sq (bandNorm_nonneg _ _ _),← mul_assoc,← mul_assoc 2 D] at hh

lemma BandMajor.weaken (h : BandMajor s r q η p C D U V) (hd : D ≤ K) :
    BandMajor s r q η p C K U V :=
  fun j hj => (h j hj).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hd (margin_pos _ _ _).le))

end FLRW
