/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file Vendor/PDEAtlas.LICENSE.
Authors: PDEAtlas Team
-/

/- Adapted from PDEAtlas Analysis/MeasureTheory/Maximal/Interval/{Weak,Strong}.
See Vendor/README.md and Vendor/PDEAtlas.NOTICE. The center-only cover uses
the general Vitali lemma with radius ratio 2. It gives dilation 3, and hence
the coefficient of §2.3 for the original family of all centered intervals. -/

import PDE.Analysis.MeasureTheory.Maximal.Interval.Strong

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace FLRW.Line

theorem center_cover {s : Set ℝ} {r : ℝ → ℝ}
    {R : ℝ} {a : ℝ≥0∞} (f : ℝ → ℝ≥0∞)
    (hr : ∀ x ∈ s, 0 < r x) (hR : ∀ x ∈ s, r x ≤ R)
    (havg : ∀ x ∈ s, a * volume (ball x (r x)) ≤ ∫⁻ y in ball x (r x), f y) :
    a * volume s ≤ 3 * ∫⁻ y, f y := by
  obtain ⟨u, hus, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement (fun x => ball x (r x)) s r
      2 (by norm_num) (fun x hx => (hr x hx).le) R hR
      (fun x hx => ⟨x, mem_ball_self (hr x hx)⟩)
  have huc : u.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun x hx ↦ ⟨x, mem_ball_self (hr x (hus hx))⟩)
  have hsub : s ⊆ ⋃ x ∈ u, ball x (3 * r x) := by
    intro x hx
    obtain ⟨y, hy, ⟨z, hz, hz'⟩, hxy⟩ := hcover x hx
    refine mem_iUnion₂.mpr ⟨y, hy, mem_ball.mpr ?_⟩
    have hzx : dist z x < r x := hz
    have hzy : dist z y < r y := hz'
    rw [dist_comm] at hzx
    linarith [dist_triangle x z y]
  have hscale (x : ℝ) : volume (ball x (3 * r x)) = 3 * volume (ball x (r x)) := by
    simp only [Real.volume_ball]
    rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hsum : (∑' x : u, ∫⁻ y in ball x.val (r x.val), f y) ≤ ∫⁻ y, f y := by
    have heq := lintegral_biUnion (μ := volume) huc
      (fun _ _ ↦ measurableSet_ball) hdisj f
    simpa only [id_eq] using heq.symm.le.trans (setLIntegral_le_lintegral _ f)
  calc
    a * volume s ≤ a * (∑' x : u, volume (ball x.val (3 * r x.val))) := by
      gcongr
      exact (measure_mono hsub).trans (measure_biUnion_le volume huc _)
    _ = 3 * ∑' x : u, a * volume (ball x.val (r x.val)) := by
      simp_rw [hscale]
      rw [ENNReal.tsum_mul_left, ← mul_assoc, mul_comm a, mul_assoc,
        ENNReal.tsum_mul_left]
    _ ≤ 3 * ∑' x : u, ∫⁻ y in ball x.val (r x.val), f y := by
      gcongr with x
      exact havg x.val (hus x.property)
    _ ≤ 3 * ∫⁻ y, f y := by gcongr

theorem center_weak {ι : Type*} (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (f : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * volume {x | ENNReal.ofReal a < intervalMaximal r f x} ≤
      3 * ∫⁻ y, f y := by
  classical
  by_cases htop : (∫⁻ y, f y) = ⊤
  · simp [htop]
  let s := {x | ENNReal.ofReal a < intervalMaximal r f x}
  have hex (x : ℝ) (hx : x ∈ s) :
      ∃ i, ENNReal.ofReal a < (∫⁻ y in ball x (r i), f y) / volume (ball x (r i)) := by
    exact lt_iSup_iff.mp hx
  let ρ : ℝ → ℝ := fun x ↦ if hx : x ∈ s then r (Classical.choose (hex x hx)) else 1
  have hρ (x : ℝ) (hx : x ∈ s) : 0 < ρ x := by
    dsimp [ρ]
    rw [dite_eq_left hx]
    exact hr _
  have havg (x : ℝ) (hx : x ∈ s) :
      ENNReal.ofReal a * volume (ball x (ρ x)) ≤ ∫⁻ y in ball x (ρ x), f y := by
    have hchoice := Classical.choose_spec (hex x hx)
    have hvol₀ : volume (ball x (r (Classical.choose (hex x hx)))) ≠ 0 := by
      rw [Real.volume_ball]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (hr _)))
    have hvol_top : volume (ball x (r (Classical.choose (hex x hx)))) ≠ ⊤ := by
      rw [Real.volume_ball]
      exact ENNReal.ofReal_ne_top
    have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hvol₀) (Or.inl hvol_top)).mp hchoice
    simpa only [ρ, dite_eq_left hx] using hmul.le
  have hbound (x : ℝ) (hx : x ∈ s) : ρ x ≤ (∫⁻ y, f y).toReal / (2 * a) := by
    have hle := ENNReal.toReal_mono htop ((havg x hx).trans (setLIntegral_le_lintegral _ f))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, Real.volume_ball,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hρ x hx).le)] at hle
    apply (le_div_iff₀ (mul_pos (by norm_num) ha)).mpr
    nlinarith
  exact center_cover f hρ hbound havg

theorem truncated_weak {ι : Type*} (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (f : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * volume {x | ENNReal.ofReal (2 * a) < intervalMaximal r f x} ≤
      3 * ∫⁻ y in {y | ENNReal.ofReal a < f y}, f y := by
  let g := {y | ENNReal.ofReal a < f y}.indicator f
  have hsub : {x | ENNReal.ofReal (2 * a) < intervalMaximal r f x} ⊆
      {x | ENNReal.ofReal a < intervalMaximal r g x} := by
    intro x hx
    by_contra hnot
    have hlow : intervalMaximal r g x ≤ ENNReal.ofReal a := le_of_not_gt hnot
    have hle : intervalMaximal r f x ≤ ENNReal.ofReal a + ENNReal.ofReal a := by
      calc
        _ ≤ intervalMaximal r g x + ENNReal.ofReal a :=
          intervalMaximal_le_truncated_add r hr f (ENNReal.ofReal a) x
        _ ≤ _ := by gcongr
    have heq : ENNReal.ofReal a + ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
      rw [← ENNReal.ofReal_add ha.le ha.le, two_mul]
    rw [heq] at hle
    exact not_lt_of_ge hle hx
  calc
    _ ≤ ENNReal.ofReal a * volume {x | ENNReal.ofReal a < intervalMaximal r g x} := by
      gcongr
    _ ≤ 3 * ∫⁻ y, g y := center_weak r hr g ha
    _ ≤ _ := by
      gcongr 1
      exact lintegral_indicator_le f _

end FLRW.Line
