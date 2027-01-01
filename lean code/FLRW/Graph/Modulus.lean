import FLRW.Graph.Independence
import FLRW.TerminalDefinitions
import FLRW.Graph.RadialTails

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t : ℝ}
  {U V W : CField d} {P Q : SquarePartition d} {j : ℕ}
  {X : Type*} {l : Filter X} {F : X → CField d}

theorem Allowed.Y_iff (ha : M.Allowed s b₁) (P : SquarePartition d)
    (hw : InH b₁ 0 W) (r : ℝ) :
    BandFinite s r (M.B P W) ↔ BandFinite s r (M.Y P W) := by
  obtain ⟨b,S,γ,ζ,η,h⟩ := ha
  have hb := hw.lower h.sub.2.2 0
  have hh : HBound b 0 W (1+hNorm b 0 W) :=
    hb.bound.mono (le_add_of_nonneg_left zero_le_one)
  obtain ⟨g⟩ := h.graph P (add_pos_of_pos_of_nonneg zero_lt_one (hNorm_nonneg b 0 W))
  have := h.eta
  exact bandFinite_iff_error r (by positivity : 0 < 3*η) (fun j hj => g.BY hh hj)

theorem Allowed.power_iff (ha : M.Allowed s b₁) (P : SquarePartition d)
    (hw : InH b₁ 0 W) (r : ℝ) :
    M.PowerIn s r W ↔ BandFinite s r (M.radialBands P W) := by
  have hb := (hw.bounded ha.suborder.1).1
  obtain ⟨V,hV⟩ := M.magnitude_law.acts (supNorm_nonneg W) (hb.in_ball le_rfl)
  have he : M.PowerIn s r W ↔ InH s r V := by
    constructor
    · rintro ⟨u,hu,h⟩
      rwa [← Acts.unique (show Acts M.magnitude W u from h) hV]
    exact fun hv => ⟨V,hv,hV⟩
  obtain ⟨b,S,γ,ζ,η,h⟩ := ha
  have ht := (hw.lower h.sub.2.2 0).bound
  obtain ⟨C,hc,hC⟩ := h.magnitude_estimate P
  have := h.eta
  rw [he,P.plancherel]
  exact bandFinite_iff_error r (by positivity : 0 < 4*η) (fun j hj => hC hj ht hV)

theorem power_of_terminal (ha : M.Allowed s b₁) (hw : W ∈ (M.Terminal P s r b₁).carrier) :
    M.PowerIn s r W :=
  (ha.power_iff P hw.1 r).mpr (radial_finite (hw.1.bounded ha.suborder.1).1
    ((ha.Y_iff P hw.1 r).mp hw.2))

theorem terminal_intersection (ha : M.Allowed s b₁) (P : SquarePartition d) (r : ℝ) :
    (M.Terminal P s r b₁).carrier ∩ (H d s r).carrier =
      {W | InH s r W ∧ M.PowerIn s (r+1) W} := by
  ext W
  change (InH b₁ 0 W ∧ BandFinite s r (M.B P W)) ∧ InH s r W ↔
    InH s r W ∧ M.PowerIn s (r+1) W
  by_cases hw : InH s r W
  · have hb := hw.lower ha.suborder.2 0
    have h := (hb.bounded ha.suborder.1).1
    rw [ha.Y_iff P hb,M.Y_iff_radial P h hw,ha.power_iff P hb]
    exact ⟨fun hh => ⟨hw,hh.1.2⟩,fun hh => ⟨⟨hb,hh.2⟩,hw⟩⟩
  simp [hw]

theorem terminal_geometry (ha : M.Allowed s b₁) (P : SquarePartition d) (r : ℝ) :
    M.TerminalGeometry s r b₁ P :=
  ⟨fun _ hw _ hu => terminal_sub hw hu,terminal_complete P r ha,
    fun Q _ hc => terminal_independent ha hc P Q r,
    (terminal_inclusions ha P r).1,(terminal_inclusions ha P r).2,
    fun _ hw => power_of_terminal ha hw,terminal_intersection ha P r⟩

end FLRW.Model
