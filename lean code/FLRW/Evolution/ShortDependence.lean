import FLRW.Evolution.StrongStability
import FLRW.Evolution.Local

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s r C R x l b : ℝ} {v : Amplitude d}
  {X : Type*} {L : Filter X} [L.IsCountablyGenerated] {A : X → Amplitude d}

def ConvergesOn (s r : ℝ) (I : Set ℝ) (A : X → Amplitude d) (L : Filter X)
    (v : Amplitude d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in L, ∀ t ∈ I, hNorm s r (A n t - v t) < ε

lemma ConvergesOn.atPoint {I : Set ℝ} (h : ConvergesOn s r I A L v)
    (hv : M.Trajectory s r I v) (ha : ∀ᶠ n in L, M.Trajectory s r I (A n)) (hx : x ∈ I) :
    HTendsto s r (fun n => A n x) L (v x) := by
  refine ⟨hv.mem hx,ha.mono fun _ hn => hn.mem hx,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [h ε hε] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hNorm_nonneg _ _ _)]
  exact hn _ hx

lemma ConvergesOn.join {m : ℝ} (h : ConvergesOn s r (Icc l m) A L v)
    (h' : ConvergesOn s r (Icc m b) A L v) : ConvergesOn s r (Icc l b) A L v := by
  intro ε hε
  filter_upwards [h ε hε,h' ε hε] with n hn hn'
  intro t ht
  rcases le_total t m with hm | hm
  · exact hn t ⟨ht.1,hm⟩
  · exact hn' t ⟨hm,ht.2⟩

theorem Window.depend (h : M.Window s r C R (Icc l b))
    (hβ : 1 ≤ M.β) (hx : x ∈ Icc l b)
    (hv : M.Trajectory s r (Icc l b) v) (hB : ∀ t ∈ Icc l b, HBound s r (v t) R)
    (hr : hNorm s r (v x) < R/2)
    (ha : ∀ᶠ n in L, M.Trajectory s r (Icc l b) (A n))
    (ht : HTendsto s r (fun n => A n x) L (v x)) :
    ConvergesOn s r (Icc l b) A L v := by
  refine hv.stable hβ h.ctl h.int hB hx ?_ ht
  filter_upwards [ha,ht.norm.eventually (gt_mem_nhds hr)] with n hn he
  obtain ⟨w,hw,heq,hr'⟩ := h.restart hx (u := A n x) ⟨hn.mem hx,le_of_lt he⟩
  have hh := hw.unique hn hβ hx heq
  exact ⟨hn,fun t ht' => by rw [← hh ht']; exact hr' _ ht'⟩

end FLRW.Model
