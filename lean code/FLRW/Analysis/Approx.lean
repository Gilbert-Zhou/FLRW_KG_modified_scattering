import FLRW.Analysis.Near
import FLRW.SobolevComplete

noncomputable section
open Real Set Filter Topology
namespace FLRW
variable {d : ℕ} {s r b q ε : ℝ} {X : Type*} {A : Domain X} {U : Set X}
  {f g : X → CField d} {u : CField d} {l : Filter X}

theorem h_closed_iff : u ∈ (H d s r).ClosedBallAt 0 ε ↔ HBound s r u ε := by
  change InH s r u ∧ hNorm s r (u-0) ≤ ε ↔ _
  rw [sub_zero]
  rfl

lemma HTendsto.congr (h : HTendsto s r f l u) (he : f =ᶠ[l] g) :
    HTendsto s r g l u := by
  refine ⟨h.atLimit,?_,h.tends.congr' ?_⟩
  · filter_upwards [h.near,he] with x hx h'
    rwa [← h']
  · filter_upwards [he] with x hx
    rw [hx]

theorem hMaps_of_approx {B : ℕ → ℝ} (hu : U ⊆ A.carrier)
    (ht : Tendsto B atTop (𝓝 0))
    (h : ∀ n, ∃ g : X → CField d, A.Maps (H d b q) g U ∧
      ∀ x ∈ U, HBound b q (f x-g x) (B n)) :
    A.Maps (H d b q) f U := by
  have hp : MapsTo f U (H d b q).carrier := by
    obtain ⟨g,hg,he⟩ := h 0
    intro x hx
    have ha := (he x hx).1.add (hg.2.1 hx)
    rwa [sub_add_cancel] at ha
  refine ⟨hu,hp,?_⟩
  intro x hx e he
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < e/3 by linarith))).exists
  obtain ⟨g,hg,ha⟩ := h n
  obtain ⟨δ,hd,hc⟩ := hg.2.2 x hx (e/3) (by linarith)
  refine ⟨δ,hd,?_⟩
  intro y hy hyx
  have h1 : HBound b q (g y-g x) (e/3) :=
    ⟨InH.sub (hg.2.1 hy) (hg.2.1 hx),(hc y hy hyx).le⟩
  have h2 := ((ha y hy).add h1).sub (ha x hx)
  rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at h2
  change hNorm b q (f y-f x) < e
  exact h2.2.trans_lt (by change B n < e/3 at hn; linarith)

end FLRW
