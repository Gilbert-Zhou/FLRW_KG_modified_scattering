import FLRW.Graph.Radial

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}

lemma norm_ae_eq (h : ∀ᵐ x ∂volume, ‖W x‖ = ‖U x‖) : ‖W‖ = ‖U‖ :=
  le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ he => he.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ he => he.ge))

lemma linearShear_cont (M : Model d) : Continuous M.linearShear :=
  M.shear_cont.const_smul (-Complex.I*(M.κ:ℂ))

lemma phaseOp_norm (M : Model d) (t : ℝ) (h : Bounded W) (V : CField d) :
    ‖M.phaseOp t W V‖ = ‖V+t • df M.linearShear W V‖ := by
  apply norm_ae_eq
  filter_upwards [M.phaseOp_ae t h V,df_ae M.linearShear_cont h V,
    Lp.coeFn_add V (t • df M.linearShear W V),Lp.coeFn_smul t (df M.linearShear W V)]
    with x hx hy ha hb
  rw [hx,ha,Pi.add_apply,hb,Pi.smul_apply,hy]
  exact M.phaseD_size _ _ _

lemma shearOp_norm (M : Model d) (h : Bounded W) (V : CField d) :
    ‖df M.linearShear W V‖ = M.shearRatio*‖df M.magnitudeD W V‖ := by
  have he : ‖df M.linearShear W V‖ = ‖M.shearRatio • df M.magnitudeD W V‖ := by
    apply norm_ae_eq
    filter_upwards [df_ae M.linearShear_cont h V,df_ae M.magnitudeD_cont h V,
      Lp.coeFn_smul M.shearRatio (df M.magnitudeD W V)] with x hx hy hs
    rw [hx,hs,Pi.smul_apply,hy,norm_smul,Real.norm_of_nonneg M.shearRatio_pos.le]
    exact M.linearShear_size _ _
  rwa [norm_smul,Real.norm_of_nonneg M.shearRatio_pos.le] at he

lemma radial_norm (M : Model d) (h : Bounded W) (V : CField d) (t : ℝ) :
    ‖df M.magnitudeD W V‖ ≤ (M.p * supNorm W^M.k)*‖M.phaseOp t W V‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [M.phaseOp_ae t h V,df_ae M.magnitudeD_cont h V,h.ae_le] with x hx hy hs
  rw [hx,hy]
  exact (M.magnitudeD_phase _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) hs M.k_pos.le) M.p_pos.le)
      (norm_nonneg _))

def radialBands (M : Model d) (P : SquarePartition d) (W : CField d) (j : ℕ) :=
  df M.magnitudeD W (P.project j W)

lemma Y_shear (M : Model d) (P : SquarePartition d) (h : Bounded W) (j : ℕ) :
    ‖M.Y P W j‖ ≤ ‖P.project j W‖+M.transition j*M.shearRatio*‖M.radialBands P W j‖ ∧
    M.transition j*M.shearRatio*‖M.radialBands P W j‖ ≤ ‖M.Y P W j‖+‖P.project j W‖ := by
  rw [Y,M.phaseOp_norm _ h]
  have he : ‖M.transition j • df M.linearShear W (P.project j W)‖ =
      M.transition j*M.shearRatio*‖M.radialBands P W j‖ := by
    rw [norm_smul,Real.norm_of_nonneg (M.transition_nn j),M.shearOp_norm h,← mul_assoc]
    rfl
  rw [← he]
  exact ⟨norm_add_le _ _,by
    have ht := norm_sub_le (P.project j W+M.transition j • df M.linearShear W (P.project j W))
      (P.project j W)
    rwa [add_sub_cancel_left] at ht⟩

end FLRW.Model
