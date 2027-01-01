import FLRW.Periodic.Lift

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
open Taylor
variable {d : ℕ} {A B C L t : ℝ} {W : CField d}


variable {F G : ℂ → Der}

lemma df_ext (hW : Bounded W) (h : Continuous F) {T : ROp d}
    (he : ∀ v, (T v : Space d → ℂ) =ᵐ[volume] fun x => F (W x) (v x)) :
    T = df F W := by
  apply ContinuousLinearMap.ext
  intro v
  exact Lp.ext ((he v).trans (df_ae h hW v).symm)

lemma df_sub (hW : Bounded W) (h : Continuous F) (k : Continuous G) :
    df (fun z => F z-G z) W = df F W-df G W := by
  symm
  apply df_ext hW (h.sub k)
  intro v
  filter_upwards [Lp.coeFn_sub (df F W v) (df G W v),df_ae h hW v,df_ae k hW v] with x hx h1 h2
  rw [sub_apply,hx,Pi.sub_apply,h1,h2]
  rfl

lemma df_add (hW : Bounded W) (h : Continuous F) (k : Continuous G) :
    df (fun z => F z+G z) W = df F W+df G W := by
  symm
  apply df_ext hW (h.add k)
  intro v
  filter_upwards [Lp.coeFn_add (df F W v) (df G W v),df_ae h hW v,df_ae k hW v] with x hx h1 h2
  rw [add_apply,hx,Pi.add_apply,h1,h2]
  rfl

lemma df_comp (hW : Bounded W) (h : Continuous F) (k : Continuous G) :
    df (fun z => (F z).comp (G z)) W = (df F W).comp (df G W) := by
  symm
  apply df_ext hW (h.clm_comp k)
  intro v
  filter_upwards [df_ae h hW (df G W v),df_ae k hW v] with x hx hy
  rw [ContinuousLinearMap.comp_apply,hx,hy]
  rfl

lemma df_smul (hW : Bounded W) (h : Continuous F) (a : ℝ) :
    df (fun z => a • F z) W = a • df F W := by
  symm
  apply df_ext hW (h.const_smul a)
  intro v
  filter_upwards [Lp.coeFn_smul a (df F W v),df_ae h hW v] with x hx h1
  rw [smul_apply,hx,Pi.smul_apply,h1]
  rfl

lemma df_bound (hW : Bounded W) (hL : supNorm W ≤ L) (h : Continuous F)
    (hc : 0 ≤ C) (hb : ∀ z : ℂ, ‖z‖ ≤ L → ‖F z‖ ≤ C) : ‖df F W‖ ≤ C :=
  (derivative_matrix h (hW.ae_le.mono fun _ hx => hx.trans hL) hb).norm_le hc

end FLRW
