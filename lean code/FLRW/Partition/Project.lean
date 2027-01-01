import FLRW.Analysis.SobolevLp
import FLRW.Analysis.Dominated

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ContDiff
namespace FLRW.SquarePartition
variable {d : ℕ} (P : SquarePartition d) {s b r C : ℝ} {j : ℕ} {f g : CField d} {ξ : Space d}

lemma project_add (j : ℕ) (f g : CField d) :
    P.project j (f+g) = P.project j f + P.project j g := by
  apply FT.injective
  rw [map_add]
  apply Lp.ext
  have h := P.project_ae j (f+g)
  rw [map_add] at h
  filter_upwards [h,P.project_ae j f,P.project_ae j g,Lp.coeFn_add (FT f) (FT g),
    Lp.coeFn_add (FT (P.project j f)) (FT (P.project j g))] with ξ hx hf hg h1 h2
  simp only [hx,h2,h1,Pi.add_apply,hf,hg,smul_add]

lemma project_smul (j : ℕ) (c : ℂ) (f : CField d) :
    P.project j (c • f) = c • P.project j f := by
  apply FT.injective
  rw [map_smul]
  apply Lp.ext
  have h := P.project_ae j (c • f)
  rw [map_smul] at h
  filter_upwards [h,P.project_ae j f,Lp.coeFn_smul c (FT f),Lp.coeFn_smul c (FT (P.project j f))]
    with ξ hx hf h1 h2
  simp only [hx,h2,h1,Pi.smul_apply,hf]
  exact smul_comm _ _ _

def op (j : ℕ) : CField d →L[ℂ] CField d :=
  LinearMap.mkContinuous
    ({ toFun := P.project j, map_add' := P.project_add j, map_smul' := P.project_smul j } : CField d →ₗ[ℂ] CField d)
    1 (fun v => by rw [one_mul]; exact P.project_norm_le _ _)

@[simp] lemma op_apply (j : ℕ) (f : CField d) : P.op j f = P.project j f := rfl

lemma project_sub (j : ℕ) (f g : CField d) :
    P.project j (f-g) = P.project j f - P.project j g := (P.op j).map_sub f g

@[simp] lemma project_zero (j : ℕ) : P.project j 0 = 0 := (P.op j).map_zero

lemma project_lip (j : ℕ) (f g : CField d) :
    ‖P.project j f-P.project j g‖ ≤ ‖f-g‖ := by rw [← P.project_sub]; exact P.project_norm_le _ _

lemma project_twice_ae (j : ℕ) (f : CField d) :
    FT (P.project j (P.project j f)) =ᵐ[volume] fun ξ => P.symbol j ξ ^ 2 • FT f ξ := by
  filter_upwards [P.project_ae j (P.project j f),P.project_ae j f] with ξ h1 h2
  rw [h1,h2,smul_smul,pow_two]

lemma mass_le (t : Finset ℕ) (ξ : Space d) :
    ∑ j ∈ t, P.symbol j ξ ^ 2 ≤ 1 :=
  ((P.squares ξ).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq (P.squares ξ).tsum_eq

lemma partial_ae (t : Finset ℕ) (f : CField d) :
    FT (∑ j ∈ t, P.project j (P.project j f)) =ᵐ[volume] fun ξ =>
      (∑ j ∈ t, P.symbol j ξ ^ 2) • FT f ξ := by
  rw [map_sum]
  filter_upwards [Lp.coeFn_fun_finsetSum t (fun j => FT (P.project j (P.project j f))),
    ae_all_iff.mpr (fun j => P.project_twice_ae j f)] with ξ h h'
  rw [h,Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => h' j

theorem reconstruct (f : CField d) : HasSum (fun j => P.project j (P.project j f)) f := by
  have ht : Tendsto (fun t : Finset ℕ => FT (∑ j ∈ t, P.project j (P.project j f)))
      atTop (𝓝 (FT f)) := by
    apply tendsto_dom (.of_forall fun t => (P.partial_ae t f).symm) (Lp.memLp (FT f)).norm
    · refine .of_forall fun t => .of_forall fun ξ => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (P.mass_le t ξ)
    filter_upwards with ξ
    have h : Tendsto (fun t : Finset ℕ => ∑ j ∈ t, P.symbol j ξ ^ 2) atTop (𝓝 1) :=
      P.squares ξ
    simpa only [one_smul] using h.smul_const (FT f ξ)
  have hh := (FT.symm.continuous.tendsto _).comp ht
  simp only [Function.comp_def,FT.symm_apply_apply] at hh
  exact hh

end FLRW.SquarePartition
