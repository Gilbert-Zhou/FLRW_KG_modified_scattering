import FLRW.Graph.Metric
import FLRW.Analysis.Near

noncomputable section
open Real Filter Topology Set
namespace FLRW
variable {d : ℕ} {s b r : ℝ} {f : ℕ → CField d} {u : CField d}

lemma HTendsto.uniform (h : HTendsto s r f atTop u) (hf : ∀ n, InH s r (f n)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, HBound s r (f n) A := by
  obtain ⟨B,hB⟩ := h.norm.bddAbove_range
  exact ⟨max B 1,by positivity, fun n => ⟨hf n,(hB (mem_range_self n)).trans (le_max_left _ _)⟩⟩

namespace Domain
variable {X Y Z : Type*} {A : Domain X} {B : Domain Y} {C : Domain Z}
  {F : X → Y} {G : Y → Z} {U : Set X} {V : Set Y} {x : X}

lemma maps_of_seq (ha : A.IsMetric) (hu : U ⊆ A.carrier) (hh : MapsTo F U B.carrier)
    (ht : ∀ x ∈ U, ∀ u : ℕ → X, (∀ n, u n ∈ U) →
      Tendsto (fun n => A.dist (u n) x) atTop (𝓝 0) →
      Tendsto (fun n => B.dist (F (u n)) (F x)) atTop (𝓝 0)) :
    A.Maps B F U := by
  refine ⟨hu,hh,?_⟩
  intro x hx ε hε
  by_contra! hn
  choose u h1 h2 h3 using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  have hm := ht x hx u h1 (squeeze_zero (fun n => ha.1 _ (hu (h1 n)) _ (hu hx))
    (fun n => (h2 n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact (not_lt_of_ge (ge_of_tendsto hm (Eventually.of_forall h3))) hε

lemma Maps.tends {I : Type*} {l : Filter I} {f : I → X}
    (h : A.Maps B F U) (hb : B.IsMetric) (hx : x ∈ U)
    (hf : ∀ᶠ n in l, f n ∈ U) (ht : Tendsto (fun n => A.dist (f n) x) l (𝓝 0)) :
    Tendsto (fun n => B.dist (F (f n)) (F x)) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [hf] with n hn
    exact hc.trans_le (hb.1 _ (h.2.1 hn) _ (h.2.1 hx))
  intro ε he
  obtain ⟨δ,hδ,hc⟩ := h.2.2 x hx ε he
  filter_upwards [hf,ht.eventually (gt_mem_nhds hδ)] with n hn hd
  exact hc _ hn hd

lemma Neighborhood.inter_preimage {y : Y}
    (hu : A.Neighborhood x U) (hv : B.Neighborhood y V)
    (h : A.Maps B F U) (he : F x = y) : A.Neighborhood x (U ∩ F ⁻¹' V) := by
  obtain ⟨R,hR,hr⟩ := hu.2.2
  obtain ⟨ε,hε,hs⟩ := hv.2.2
  obtain ⟨δ,hδ,hc⟩ := h.2.2 x hu.1 ε hε
  refine ⟨⟨hu.1,show F x ∈ V by rw [he];exact hv.1⟩,fun _ hz => hu.2.1 hz.1,
    min R δ,lt_min hR hδ,?_⟩
  intro z hz
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hz.2
  have hz' := hr (show z ∈ A.BallAt x R from ⟨hz.1,h1⟩)
  exact ⟨hz',hs ⟨h.2.1 hz',he ▸ hc _ hz' h2⟩⟩

lemma local_homeo {g : Y → X} (hf : A.Maps B F U) (hg : B.Maps A g V)
    (hl : ∀ u ∈ U, F u ∈ V → g (F u) = u)
    (hr : ∀ v ∈ V, g v ∈ U → F (g v) = v) :
    A.HomeoOn B F g (U ∩ F ⁻¹' V) (V ∩ g ⁻¹' U) := by
  refine ⟨hf.mono inter_subset_left,hg.mono inter_subset_left,?_,?_,
    fun u hu => hl u hu.1 hu.2,fun v hv => hr v hv.1 hv.2⟩
  · intro u hu
    exact ⟨hu.2,show g (F u) ∈ U by rw [hl u hu.1 hu.2];exact hu.1⟩
  intro v hv
  exact ⟨hv.2,show F (g v) ∈ V by rw [hr v hv.1 hv.2];exact hv.1⟩

end Domain
end FLRW
