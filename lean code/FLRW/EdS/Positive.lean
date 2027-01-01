import FLRW.Analysis.Length

/-! Strict positivity of the coefficient of logarithmic gradient growth. -/
noncomputable section
open Real MeasureTheory Filter Topology
namespace FLRW
variable {d : ℕ} {W : CField d} {w : Space d → ℂ} {G : Fin d → CField d}

theorem Bounded.modulus_bounded (hb : Bounded W) : Bounded (modulus W) := by
  refine (bounded_of_ae ?_ (supNorm_nonneg W)).1
  filter_upwards [modulus_ae W,hb.ae_le] with x hx hh
  simpa only [hx,Complex.norm_real,norm_norm] using hh

theorem weighted_gradient_pos [NeZero d] (hw : Rep W w) (hb : Bounded W)
    (hg : WeakGradient (modulus W) G) (hne : W ≠ 0) :
    ∃ A : Fin d → CField d, (∀ i, ∀ᵐ x ∂volume, A i x = (‖W x‖:ℂ) * G i x) ∧
      0 < gradNorm A := by
  have hr := hw.modulus_rep
  have hm := hr.multBound hb.modulus_bounded
  let A := fun i => hm.act (G i)
  refine ⟨A,?_,?_⟩
  · intro i
    filter_upwards [hm.ae (G i),hw.2] with x hx hx'
    exact hx.trans (by rw [hx'])
  by_contra! hz
  have ha (i : Fin d) : A i = 0 :=
    norm_le_zero_iff.mp ((gradNorm_component A i).trans hz)
  let S := hm.act (modulus W)
  have hs : (fun x => (‖w x‖:ℂ) * (‖w x‖:ℂ)) =ᵐ[volume] S := by
    filter_upwards [hm.ae (modulus W),hr.2] with x hx hh
    exact (hx.trans (by rw [← hh])).symm
  have hS : WeakGradient S (fun i => A i + A i) :=
    hg.product hg hr hr hb.modulus_bounded hb.modulus_bounded hs
  have h0 : S = 0 := hS.eq_zero (fun i => by rw [ha,add_zero])
  have hz' : ∀ᵐ x ∂volume, (0 : CField d) x = 0 := Lp.coeFn_zero ℂ 2 volume
  apply hne
  apply Lp.ext
  filter_upwards [hz',hs,hw.2] with x hzero hx hx'
  rw [h0,hzero,hx'] at hx
  rw [hzero]
  simpa using hx

end FLRW
