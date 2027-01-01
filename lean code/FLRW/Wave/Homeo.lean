import FLRW.Wave.Maps

noncomputable section
open Real Set Filter Topology
namespace FLRW.Model
variable {d : ℕ} {M : Model d} {s b r η c C L K ε δ A D y b₁ S γ ζ t τ : ℝ}
  {U : LowConstants} {W u v : CField d} {P : SquarePartition d} {j : ℕ}
  {a : Amplitude d} {q : M.ComparisonData P s b η U}
open CriticalEstimates
namespace WaveFamily
variable (H : M.WaveFamily P s b₁)

def initialSet (r : ℝ) := H.front r ∩ H.S ⁻¹' H.back r
def finalSet (r : ℝ) := H.back r ∩ H.inverse ⁻¹' H.front r

theorem homeo (r : ℝ) :
    (FLRW.H d s r).Neighborhood 0 (H.initialSet r) ∧
    (M.Terminal P s r b₁).Neighborhood 0 (H.finalSet r) ∧
    (FLRW.H d s r).HomeoOn (M.Terminal P s r b₁) H.S H.inverse
      (H.initialSet r) (H.finalSet r) :=
  ⟨(H.front_neighborhood r).inter_preimage (H.back_neighborhood r) (H.front_maps r) H.direct_zero,
    (H.back_neighborhood r).inter_preimage (H.front_neighborhood r) (H.back_maps r) H.inverse_zero,
    Domain.local_homeo (H.front_maps r) (H.back_maps r)
      (fun _ hu hw => H.left hu.2 hw.2) (fun _ hw hu => H.right hw.2 hu.2)⟩

theorem compare (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ H.initialSet r, M.Corresponds H.b (M.ρ H.b 0/2) H.L u (H.S u) ∧
      (M.Terminal P s r b₁).dist (H.S u) 0 ≤ C*hNorm s r u ∧
      hNorm s r u ≤ C*(M.Terminal P s r b₁).dist (H.S u) 0 := by
  obtain ⟨N⟩ := norm_data P r H.sub.2
  have hp := H.cmp.scale_pos N
  refine ⟨max (H.cmp.fwdScale N) (H.cmp.bwdScale N),hp.1.trans_le (le_max_left _ _),?_⟩
  intro u hu
  have hw : H.S u ∈ H.back r := hu.2
  have ht := H.front_norm N hu.1
  have hi := (H.back_norm N hw).2
  rw [H.left hu.1.2 hw.2] at hi
  have he := (M.terminal_metric P s r b₁).1 _ ht.1 _ (M.terminal_zero P s r b₁)
  exact ⟨H.direct_corresponds hu.1.2,ht.2.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hNorm_nonneg _ _ _)),
    hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he)⟩

theorem lower_maps (ha : M.Allowed s b₁) (r : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      let D := (FLRW.H d s r).ClosedBallAt 0 ε
      (FLRW.H d s r).Maps (FLRW.H d s (r-1)) H.S D ∧
      (FLRW.H d s r).Maps (FLRW.H d s (r-1)) H.inverse D ∧
      ∀ u ∈ D, M.Corresponds H.b (M.ρ H.b 0/2) H.L u (H.S u) ∧
        M.Corresponds H.b (M.ρ H.b 0/2) H.L (H.inverse u) u := by
  obtain ⟨N⟩ := norm_data P r H.sub.2
  let D := (FLRW.H d s r).ClosedBallAt 0 (H.cut/N.low)
  have hD : D ⊆ H.front r := H.front_ball N
  have h1 := (terminal_inclusions ha P r).2
  have h2 := (terminal_inclusions ha P (r-1)).1
  rw [sub_add_cancel] at h2
  have h3 := (H.front_maps r).mono hD
  have h4 := Domain.Maps.mono h2 (show D ⊆ (FLRW.H d s r).carrier from fun _ hx => hx.1)
  have h5 : MapsTo id D (H.back (r-1)) :=
    fun _ hx => ⟨h4.2.1 hx,(hD hx).2⟩
  exact ⟨H.cut/N.low,div_pos H.cut_pos N.low_pos,Domain.Maps.comp (g:=id) (f:=H.S) h1 h3 h3.2.1,
    (H.back_maps (r-1)).comp (f:=id) h4 h5,fun _ hx =>
      ⟨H.direct_corresponds (hD hx).2,H.reverse_corresponds (hD hx).2⟩⟩

include H in
theorem waves (ha : M.Allowed s b₁) (r : ℝ) : M.WaveMaps s r b₁ P := by
  obtain ⟨h1,h2,h3⟩ := H.homeo r
  exact ⟨H.b,H.L,H.lip,H.E.sub,half_pos (M.ρ_pos H.E.bpos H.E.bpos),
    H.Lpos,H.lip_pos,H.constant,H.gap,H.initialSet r,H.finalSet r,H.S,H.inverse,
    h1,h2,h3,H.direct_zero,H.inverse_zero,H.compare r,
    fun _ hw => H.reverse_corresponds hw.1.2,H.lower_maps ha r⟩

end WaveFamily
end FLRW.Model
