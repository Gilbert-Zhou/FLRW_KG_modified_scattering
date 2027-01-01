import FLRW.Squares.Criterion

noncomputable section
open Real Set Filter Topology MeasureTheory
namespace FLRW
variable {d : ℕ} {s r A B C D K a b t : ℝ} {j : ℕ} {u v : CField d}
  {P : SquarePartition d} {ξ : Space d}
variable {U V W : ℕ → CField d} {F : ℕ → ℕ → CField d} {X : Type*} {l : Filter X}

def scaledBands (s r : ℝ) (U : ℕ → CField d) (n : ℕ) :=
  bandWeight s r (n+1) • U (n+1)

lemma scaledBands_sub (s r : ℝ) (U V : ℕ → CField d) :
    scaledBands s r (U-V) = scaledBands s r U-scaledBands s r V :=
  funext fun _ => smul_sub _ _ _

lemma scaledBands_energy (s r : ℝ) (U : ℕ → CField d) :
    Squares.energy (scaledBands s r U) = bandTerm s r U := by
  funext j
  rw [Squares.energy,scaledBands,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,bandTerm]

lemma BandFinite.scaled (h : BandFinite s r U) :
    Summable (Squares.energy (scaledBands s r U)) := by
  rw [scaledBands_energy]
  exact h

lemma BandFinite.sub (h : BandFinite s r U) (k : BandFinite s r V) : BandFinite s r (U-V) := by
  unfold BandFinite
  rw [← scaledBands_energy,scaledBands_sub]
  exact Squares.summable_sub h.scaled k.scaled

def BandTight (s r : ℝ) (F : ℕ → ℕ → CField d) :=
  Squares.Tight (fun n => bandTerm s r (F n))

lemma BandTight.finite (h : BandTight s r F) (n : ℕ) : BandFinite s r (F n) :=
  h.sum _

lemma BandTight.limit (h : BandTight s r F)
    (hc : ∀ j : ℕ, 1 ≤ j → Tendsto (fun n => F n j) atTop (𝓝 (U j))) :
    BandFinite s r U ∧ Tendsto (fun n => bandNorm s r (F n-U)) atTop (𝓝 0) := by
  have ht : Squares.Tight (fun n => Squares.energy (scaledBands s r (F n))) := by
    simp only [scaledBands_energy]
    exact h
  have hs (n : ℕ) : Tendsto (fun i => scaledBands s r (F i) n) atTop (𝓝 (scaledBands s r U n)) :=
    tendsto_const_nhds.smul (hc (n+1) (Nat.succ_pos n))
  obtain ⟨k,t⟩ := Squares.of_coords ht hs
  rw [scaledBands_energy] at k
  refine ⟨k,?_⟩
  simp only [← scaledBands_sub,scaledBands_energy] at t
  simpa only [bandNorm,sqrt_zero] using t.sqrt

lemma BandTight.of_limit (h : ∀ n, BandFinite s r (F n)) (k : BandFinite s r U)
    (ht : Tendsto (fun n => bandNorm s r (F n-U)) atTop (𝓝 0)) : BandTight s r F := by
  have hh := ht.pow 2
  simp only [bandNorm_sq,zero_pow (by decide : 2 ≠ 0)] at hh
  have he : Tendsto (fun n => ∑' j, Squares.energy
      (scaledBands s r (F n)-scaledBands s r U) j) atTop (𝓝 0) := by
    simp only [← scaledBands_sub,scaledBands_energy]
    exact hh
  have he' := ((Squares.criterion (fun n => (h n).scaled) k.scaled).mp he).2
  simp only [scaledBands_energy] at he'
  exact he'

end FLRW
