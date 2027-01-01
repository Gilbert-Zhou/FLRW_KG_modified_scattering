import FLRW.Composition.UnitBand

/-! Uniform scale-dependent rotation bound for any input satisfying
the spectral support and lower norm bounds of the cutoff in eq:scaled. -/
noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW.Model
open Smoothing Taylor Radial
variable {d : ℕ} {M : Model d} {D s b S γ A L t : ℝ}

lemma rotation_stretch (M : Model d) {B : ℝ} (hb : 0 < B) (t : ℝ) (u : CField d) :
    M.R t u = stretch B (M.R (t*B^M.k) (stretch B⁻¹ u)) := by
  have he : Acts (phase M.κ M.k (t*B^M.k)) (stretch B⁻¹ u)
      (M.R (t*B^M.k) (stretch B⁻¹ u)) := M.R_ae _ _
  exact Acts.unique (M.R_ae _ _) (he.unscale hb (M.phase_stretch hb t))

theorem ScaleGap.band (hg : M.ScaleGap D s b S γ) (hd : 0 < D)
    (ha : 0 ≤ A) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 1 ≤ t → ∀ u : CField d,
      InBall (A*t^D) u → HBound b 0 u L → HBound S 0 (M.R t u) (C*t^S) := by
  let B := 1+embeddingConst d b * L
  have he := embeddingConst_nonneg d b
  have hb : 0 < B := by unfold B; positivity
  have hi := (inv_pos.mpr hb).le
  obtain ⟨C,hC,hc⟩ := hg.band_unit hd ha (mul_nonneg hi hl) (B^M.k)
  refine ⟨1+B*C,by positivity,?_⟩
  intro t ht u hR hu
  obtain ⟨hf,hf'⟩ := hu.1.bounded hg.sub.1
  have hu' : u ∈ ball d B := hf.in_ball ((hf'.trans
    (mul_le_mul_of_nonneg_left hu.2 he)).trans (le_add_of_nonneg_left zero_le_one))
  have h := hc t ht _ (hR.stretch B⁻¹) (ball_unit hu' hb) (hu.stretch hi)
  rw [M.rotation_stretch hb t u]
  have ht0 := zero_lt_one.trans_le ht
  refine (h.stretch hb.le).mono ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem scaled_rotation (M : Model d) (hs : M.Regular s) (hd : 0 < D) :
    ∃ b S : ℝ, Suborder d s b ∧ s < S ∧ M.CompOrder S ∧
    ∀ A L : ℝ, 0 ≤ A → 0 ≤ L →
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 1 ≤ t → ∀ u : CField d,
        InBall (A*t^D) u → HBound b 0 u L → HBound S 0 (M.R t u) (C*t^S) := by
  obtain ⟨b,S,γ,hg⟩ := M.scale_gap hs hd
  exact ⟨b,S,hg.sub,hg.above,hg.order,fun _ _ ha hl => hg.band hd ha hl⟩

end FLRW.Model
