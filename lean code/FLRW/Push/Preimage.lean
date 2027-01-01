import FLRW.Push.Inverse

noncomputable section
open Real MeasureTheory Filter Set Topology
namespace FLRW

/-- A countable cover by pieces with a Lipschitz inverse. No measurability
of the pieces is needed for the outer-measure estimate. -/
theorem regular_preimage_null (f : ℝ → ℝ) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ x ∂volume, ∀ a ≠ (0:ℝ), HasDerivAt f a x → f x ∉ N := by
  let S (n : ℕ) (u v : ℚ) := {x : ℝ | x ∈ Ioo (u:ℝ) (v:ℝ) ∧ f x ∈ N ∧
    ∀ y ∈ Ioo (u:ℝ) (v:ℝ), dist y x ≤ (n:ℝ)*dist (f y) (f x)}
  have hS (n : ℕ) (u v : ℚ) : volume (S n u v) = 0 :=
    restricted_preimage_null (f:=f) (n:=n) hN (fun _ h => h.2.1)
      (fun x hx y hy => hy.2.2 x hx.1)
  have hz : volume (⋃ n, ⋃ u, ⋃ v, S n u v) = 0 :=
    measure_iUnion_null fun n => measure_iUnion_null fun u => measure_iUnion_null (hS n u)
  apply ae_iff.mpr
  refine measure_mono_null ?_ hz
  intro x hx
  by_contra hs
  apply hx
  intro a ha h hf
  obtain ⟨n,hn⟩ := inverse_radius h ha
  obtain ⟨l,r,hx',hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn hx'.1
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hx'.2
  exact hs (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨u,mem_iUnion.mpr
    ⟨v,⟨hu',hv⟩,hf,fun y hy => hh ⟨hu.trans hy.1,hy.2.trans hv'⟩⟩⟩⟩)

end FLRW
