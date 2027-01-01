import FLRW.Band.Linearization

noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace FLRW.SquarePartition
variable {d : ℕ} (P : SquarePartition d) {M : Model d} {s b r t y : ℝ} {u : CField d}

def realProj (j : ℕ) (v : RField d) := realPart (P.project j (complexify v))
def dataProj (j : ℕ) (X : Data d) := (P.realProj j X.1,P.realProj j X.2)

lemma realProj_ae (j : ℕ) (v : RField d) :
    (FT (complexify (P.realProj j v)) : Space d → ℂ) =ᵐ[volume]
      fun ξ => P.symbol j ξ • FT (complexify v) ξ := by
  apply realSignal_spec (P.band_mem j (complexify v))
  filter_upwards [hermitian_complexify v] with ξ h
  rw [P.even,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,h]

lemma realProj_eq (j : ℕ) (v : RField d) :
    complexify (P.realProj j v) = P.project j (complexify v) :=
  FT.injective (Lp.ext ((P.realProj_ae j v).trans (P.project_ae j _).symm))

@[simp] lemma realProj_zero (j : ℕ) : P.realProj j 0 = 0 := by simp [realProj]

lemma project_pack (j : ℕ) (X : Data d) :
    P.project j (pack X) = pack (P.dataProj j X) := by
  simp only [pack,dataProj,P.project_sub,P.project_smul,P.realProj_eq]

lemma unpack_project (j : ℕ) (w : CField d) :
    unpack (P.project j w) = P.dataProj j (unpack w) := by
  have h := P.project_pack j (unpack w)
  rw [pack_unpack] at h
  rw [h,unpack_pack]

lemma dataProj_ae (j : ℕ) (X : Data d) :
    freqPair (P.dataProj j X) =ᵐ[volume] fun ξ => P.symbol j ξ • freqPair X ξ := by
  filter_upwards [P.realProj_ae j X.1,P.realProj_ae j X.2] with ξ hx hy
  exact Prod.ext hx hy

lemma ampProj_ae (j : ℕ) (w : CField d) :
    ampPair (P.project j w) =ᵐ[volume] fun ξ => P.symbol j ξ • ampPair w ξ := by
  rw [ampPair,P.unpack_project]
  exact P.dataProj_ae j _

theorem spectral (j : ℕ) {X : Data d} (h : M.Spectral t u X) :
    M.Spectral t (P.project j u) (P.dataProj j X) := by
  filter_upwards [P.dataProj_ae j X,P.ampProj_ae j u,h] with ξ h1 h2 h3
  simp only [applySymbol,h1,h2,h3,map_smul]

end FLRW.SquarePartition
