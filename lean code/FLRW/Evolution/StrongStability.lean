import FLRW.Evolution.Variation
import FLRW.Evolution.WeakStability

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r C R x : ℝ} {u v : CField d} {I E : Set ℝ} {a b : Amplitude d}

theorem anchored_bound {hw : CoerciveWeight d s r} {f g : Amplitude d}
    (hf : HIntegrable hw f volume) (hg : HIntegrable hw g volume)
    (hu : InH s r u) (hv : InH s r v) (E : Set ℝ) (y : ℝ) :
    HBound s r (anchored E u f y-anchored E v g y)
      (hNorm s r (u-v)+2*(∫ t, hNorm s r (f t-g t))) := by
  unfold anchored
  rw [show ∀ X Y A B : CField d, u+X-A-(v+Y-B) = u-v+(X-Y)-(A-B) from
    fun _ _ _ _ => by abel]
  exact (((hu.sub hv).bound.add (hf.diffBound hg (Iic y))).sub
    (hf.diffBound hg E)).mono (by linarith)

namespace Model
variable {M : Model d} {X : Type*} {L : Filter X} [L.IsCountablyGenerated]
  {A : X → Amplitude d} {U : X → CField d}

lemma Trajectory.anchor (ha : M.Trajectory s r I a)
    (hc : M.RhsControl s r C) (hF : IntegrableOn M.fade I)
    (hA : ∀ t ∈ I, HBound s r (a t) R) (hx : x ∈ I) {y : ℝ} (hy : y ∈ I) :
    a y = anchored (Iic x) (a x) (M.cropped I a) y := by
  have hi := (ha.crop_integrable hc hF hA).low
  rw [anchored,add_sub_assoc,intervalIntegral.integral_Iic_sub_Iic
    hi.integrableOn hi.integrableOn,ha.crop_eq hx hy,add_sub_cancel]

theorem Trajectory.stable (hb : M.Trajectory s r I b) (hβ : 1 ≤ M.β)
    (hc : M.RhsControl s r C) (hF : IntegrableOn M.fade I)
    (hB : ∀ t ∈ I, HBound s r (b t) R) (hx : x ∈ I)
    (ha : ∀ᶠ n in L, M.Trajectory s r I (A n) ∧ ∀ t ∈ I, HBound s r (A n t) R)
    (ht : HTendsto s r (fun n => A n x) L (b x)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L, ∀ t ∈ I, hNorm s r (A n t - b t) < ε := by
  have hlow (t : ℝ) (ht' : t ∈ I) : Tendsto (fun n => A n t) L (𝓝 (b t)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh := (tendsto_iff_norm_sub_tendsto_zero.mp (ht.L2 (hb.regular.pos M))).const_mul
      (exp ((C*R^M.k)*|t-x|))
    rw [mul_zero] at hh
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
    have hsub := hb.conn.uIcc_subset hx ht'
    filter_upwards [ha] with n hn
    exact hn.1.compare hb hc hβ hx ht' (fun _ h => hn.2 _ (hsub h)) (fun _ h => hB _ (hsub h))
  have hvar := hb.variation_limit hc hF hB ha hlow
  have hsum := ht.tends.add (hvar.const_mul 2)
  rw [mul_zero,add_zero] at hsum
  intro ε hε
  filter_upwards [ha,hsum.eventually (gt_mem_nhds hε)] with n hn he
  intro t ht'
  have h := anchored_bound (hn.1.crop_integrable hc hF hn.2) (hb.crop_integrable hc hF hB)
    (hn.1.mem hx) (hb.mem hx) (Iic x) t
  rw [← hn.1.anchor hc hF hn.2 hx ht',← hb.anchor hc hF hB hx ht'] at h
  exact h.2.trans_lt he

end Model
end FLRW
