import FLRW.Squares.Closed
import FLRW.Composition.Joint
import FLRW.SobolevComplete
import FLRW.Admissible

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}

lemma terminal_low (M : Model d) (P : SquarePartition d) (s r b₁ : ℝ) (W U : CField d) :
    hNorm b₁ 0 (W-U) ≤ (M.Terminal P s r b₁).dist W U :=
  le_add_of_nonneg_right (bandNorm_nonneg _ _ _)

lemma terminal_high (M : Model d) (P : SquarePartition d) (s r b₁ : ℝ) (W U : CField d) :
    bandNorm s r (M.B P W-M.B P U) ≤ (M.Terminal P s r b₁).dist W U :=
  le_add_of_nonneg_left (hNorm_nonneg _ _ _)

lemma B_limit (M : Model d) (P : SquarePartition d)
    (h : HTendsto b r F l W) (hb : (d:ℝ)/2 < b) (j : ℕ) :
    Tendsto (fun x => M.B P (F x) j) l (𝓝 (M.B P W j)) := by
  obtain ⟨A,hA,hw,hw',he⟩ := h.bounded hb
  have hm := M.R_limit_L2 (T:=fun _ => M.transition j) tendsto_const_nhds
    (h.L2 ((by positivity : (0:ℝ) ≤ (d:ℝ)/2).trans_lt hb)) hw hw' he
  exact ((P.op j).continuous.tendsto _).comp hm

@[simp] lemma B_zero (M : Model d) (P : SquarePartition d) : M.B P 0 = 0 :=
  funext fun j => by simp [B]

lemma terminal_zero (M : Model d) (P : SquarePartition d) (s r b₁ : ℝ) :
    (0 : CField d) ∈ (M.Terminal P s r b₁).carrier :=
  ⟨inH_zero _ _,by rw [B_zero];exact bandFinite_zero s r⟩

lemma terminal_sub (h : W ∈ (M.Terminal P s r b₁).carrier)
    (k : U ∈ (M.Terminal P s r b₁).carrier) :
    BandFinite s r (M.B P W - M.B P U) := h.2.sub k.2

lemma terminal_dist_zero (M : Model d) (P : SquarePartition d) (s r b₁ : ℝ) (W : CField d) :
    (M.Terminal P s r b₁).dist W 0 = hNorm b₁ 0 W+bandNorm s r (M.B P W) := by
  simp [Terminal]

theorem terminal_metric (M : Model d) (P : SquarePartition d) (s r b₁ : ℝ) :
    (M.Terminal P s r b₁).IsMetric := by
  have hm := hMetric d b₁ 0
  refine ⟨fun _ _ _ _ => add_nonneg (hNorm_nonneg _ _ _) (bandNorm_nonneg _ _ _),?_,?_,?_⟩
  · intro W hw U hu
    constructor
    · intro he
      apply (hm.2.1 W hw.1 U hu.1).mp
      apply le_antisymm _ (hNorm_nonneg _ _ _)
      exact (le_add_of_nonneg_right (bandNorm_nonneg _ _ _)).trans_eq he
    rintro rfl
    simp [Terminal]
  · intro W hw U hu
    exact congrArg₂ (·+·) (hm.2.2.1 W hw.1 U hu.1) (bandNorm_symm _ _ _ _)
  intro W hw U hu V hv
  refine (add_le_add (hm.2.2.2 W hw.1 U hu.1 V hv.1)
    (bandNorm_triangle hw.2 hu.2 hv.2)).trans_eq ?_
  change (_+_)+(_+_) = (_+_)+(_+_)
  exact add_add_add_comm _ _ _ _

theorem terminal_complete (P : SquarePartition d) (r : ℝ) (ha : M.Allowed s b₁) :
    (M.Terminal P s r b₁).IsCompleteMetric := by
  refine ⟨M.terminal_metric P s r b₁,?_⟩
  intro F hf hc
  have hb := ha.suborder.1
  have hp : 0 < b₁ := (by positivity : (0:ℝ) ≤ d/2).trans_lt hb
  obtain ⟨U,hu,ht⟩ := (hComplete_pos (d:=d) hp 0).2 F (fun i => (hf i).1)
    (fun ε hε => by
      obtain ⟨N,hN⟩ := hc ε hε
      exact ⟨N,fun i hi j hj =>
        (M.terminal_low P s r b₁ _ _).trans_lt (hN i hi j hj)⟩)
  have hl : HTendsto b₁ 0 F atTop U := ⟨hu,.of_forall (fun i => (hf i).1),ht⟩
  obtain ⟨hm,hg⟩ := band_complete (F:=fun n => M.B P (F n)) (fun n => (hf n).2)
    (fun j _ => M.B_limit P hl hb j)
    (fun ε hε => by
      obtain ⟨N,hN⟩ := hc ε hε
      exact ⟨N,fun i hi j hj =>
        (M.terminal_high P s r b₁ _ _).trans_lt (hN i hi j hj)⟩)
  exact ⟨U,⟨hu,hm⟩,by simpa only [Terminal,zero_add] using hl.tends.add hg⟩

end FLRW.Model
