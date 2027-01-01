import FLRW.Analysis.HLimits
import FLRW.Linear.LocalComparison

noncomputable section
open Set Filter Topology
namespace FLRW
namespace Domain
variable {X Y Z : Type*} {A : Domain X} {B : Domain Y} {D : Domain Z} {x : X}
  {U : Set X} {V : Set Y} {f : X → Y} {g : Y → Z}

def near (A : Domain X) (U : Set X) (x : X) : Filter X :=
  comap (fun y => A.dist y x) (𝓝 0) ⊓ 𝓟 U

instance nearCountable : (A.near U x).IsCountablyGenerated := by
  unfold near
  infer_instance

lemma near_mem : ∀ᶠ y in A.near U x, y ∈ U :=
  eventually_inf_principal.mpr (.of_forall fun _ hy => hy)

lemma near_dist : Tendsto (fun y => A.dist y x) (A.near U x) (𝓝 0) :=
  tendsto_comap.mono_left inf_le_left

lemma near_delta {p : X → Prop} (hh : ∀ᶠ y in A.near U x, p y)
    (hn : ∀ y ∈ U, 0 ≤ A.dist y x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ U, A.dist y x < δ → p y := by
  rw [near,eventually_inf_principal,eventually_comap] at hh
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨δ,hδ,?_⟩
  intro y hy hd
  have hm : A.dist y x ∈ Metric.ball 0 δ := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (hn y hy)]
  exact h hm y rfl hy

lemma Maps.of_near (hu : U ⊆ A.carrier) (hf : MapsTo f U B.carrier)
    (hn : ∀ y ∈ U, ∀ x ∈ U, 0 ≤ A.dist y x)
    (ht : ∀ x ∈ U, Tendsto (fun y => B.dist (f y) (f x)) (A.near U x) (𝓝 0)) :
    A.Maps B f U :=
  ⟨hu,hf,fun x hx _ hε => near_delta ((ht x hx).eventually (gt_mem_nhds hε))
    (fun y hy => hn y hy x hx)⟩

lemma Maps.mono (h : A.Maps B f U) {W : Set X} (hw : W ⊆ U) : A.Maps B f W := by
  refine ⟨hw.trans h.1,h.2.1.mono_left hw,?_⟩
  intro x hx ε hε
  obtain ⟨δ,hδ,hh⟩ := h.2.2 _ (hw hx) ε hε
  exact ⟨δ,hδ,fun _ hy => hh _ (hw hy)⟩

lemma Maps.comp (hg : B.Maps D g V) (hf : A.Maps B f U) (hi : MapsTo f U V) :
    A.Maps D (g ∘ f) U := by
  refine ⟨hf.1,hg.2.1.comp hi,?_⟩
  intro x hx ε hε
  obtain ⟨δ,hδ,hh⟩ := hg.2.2 _ (hi hx) ε hε
  obtain ⟨η,hη,hf'⟩ := hf.2.2 _ hx δ hδ
  exact ⟨η,hη,fun _ hy hxy => hh _ (hi hy) (hf' _ hy hxy)⟩

end Domain

theorem h_near {d : ℕ} {s r : ℝ} {U : Set (CField d)} {x : CField d}
    (hu : U ⊆ (H d s r).carrier) (hx : x ∈ U) :
    HTendsto s r id ((H d s r).near U x) x :=
  ⟨hu hx,Domain.near_mem.mono fun _ hy => hu hy,Domain.near_dist⟩

end FLRW
