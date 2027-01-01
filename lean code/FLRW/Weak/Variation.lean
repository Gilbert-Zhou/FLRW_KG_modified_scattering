import FLRW.Weak.CutAlgebra

/-! Equivalence on each bounded frequency ball, with signed integrals in time. -/
noncomputable section
open Set MeasureTheory Filter
namespace FLRW
variable {d : ℕ} {I : Set ℝ}

theorem PrimitiveOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} {u f : ℝ → E} (h : PrimitiveOn I u f) (hJ : J ⊆ I) :
    PrimitiveOn J u f :=
  ⟨h.cont.mono hJ,fun _ _ ha hb => h.integ (hJ ha) (hJ hb),
    fun _ _ ha hb => h.eqn (hJ ha) (hJ hb)⟩

theorem primitive_of_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u f : ℝ → E} (L : E →L[ℝ] PField d) (hL : Function.Injective L)
    (hc : ContinuousOn u I) (hi : ∀ ⦃a b⦄, a ∈ I → b ∈ I → IntervalIntegrable f volume a b)
    (h : ∀ N, PrimitiveOn I (fun t => cutoff N (L (u t))) (fun t => cutoff N (L (f t)))) :
    PrimitiveOn I u f := by
  refine ⟨hc,hi,?_⟩
  intro a b ha hb
  apply hL
  apply cutoff_ext
  intro N
  rw [map_sub,map_sub,← L.intervalIntegral_comp_comm (hi ha hb)]
  have h' : IntervalIntegrable (fun t => L (f t)) volume a b :=
    ⟨L.integrable_comp (hi ha hb).1,L.integrable_comp (hi ha hb).2⟩
  rw [← (cutoff N).intervalIntegral_comp_comm h']
  exact (h N).eqn ha hb

namespace Model
variable {M : Model d} {u : Path d} {a : Amplitude d} {f : ℝ → RField d}

def CutEquation (M : Model d) (I : Set ℝ) (u : Path d) (f : ℝ → RField d) (N : ℕ) : Prop :=
  PrimitiveOn I (fun t => cutoff N (dataFT (u t)))
    (fun t => trunc N M.generator t (dataFT (u t)) + cutoff N (dataFT (0,f t)))

theorem cut_variation (hI : OrdConnected I) (hp : I ⊆ forwardTime)
    (hs : ∀ t ∈ I, M.Spectral t (a t) (u t)) (N : ℕ) :
    M.CutEquation I u f N ↔
      PrimitiveOn I (fun t => cutoff N (ampFT (a t)))
        (fun t => cutoff N (ampFT (M.source t (f t)))) := by
  constructor
  · intro h
    have he := PrimitiveOn.bilin hI BallMat.op ((M.identify_primitive N).mono hp) h
    refine PrimitiveOn.congr hI he ?_ ?_
    · intro t ht
      change _ = trunc N M.identify t (cutoff N (dataFT (u t)))
      rw [trunc_cutoff N M.identify_continuous (hp ht),(hs t ht).cut_identify N (hp ht)]
    · intro t ht
      change _ = trunc N M.dIdentify t (cutoff N (dataFT (u t))) + trunc N M.identify t
        (trunc N M.generator t (dataFT (u t)) + cutoff N (dataFT (0,f t)))
      rw [trunc_cutoff N M.dIdentify_cont (hp ht),M.trunc_dIdentify N (hp ht),map_add,
        neg_add_cancel_left,trunc_cutoff N M.identify_continuous (hp ht),
        (M.source_spec (hp ht) (f t)).cut_identify N (hp ht)]
  · intro h
    have he := PrimitiveOn.bilin hI BallMat.op ((M.evolve_primitive N).mono hp) h
    refine PrimitiveOn.congr hI he ?_ ?_
    · intro t ht
      change _ = trunc N M.evolve t (cutoff N (ampFT (a t)))
      rw [trunc_cutoff N M.evolve_continuous (hp ht),(hs t ht).cut_evolve N (hp ht)]
    · intro t ht
      change _ = trunc N M.dEvolve t (cutoff N (ampFT (a t))) +
        trunc N M.evolve t (cutoff N (ampFT (M.source t (f t))))
      rw [trunc_cutoff N M.dEvolve_cont (hp ht),M.trunc_dEvolve N (hp ht),
        (hs t ht).cut_evolve N (hp ht),trunc_cutoff N M.generator_cont (hp ht),
        trunc_cutoff N M.evolve_continuous (hp ht),(M.source_spec (hp ht) (f t)).cut_evolve N (hp ht)]

theorem all_cut_variation (hI : OrdConnected I) (hp : I ⊆ forwardTime)
    (hs : ∀ t ∈ I, M.Spectral t (a t) (u t))
    (hc : ContinuousOn a I)
    (hi : ∀ ⦃x y⦄, x ∈ I → y ∈ I →
      IntervalIntegrable (fun t => M.source t (f t)) volume x y) :
    (∀ N, M.CutEquation I u f N) ↔ PrimitiveOn I a (fun t => M.source t (f t)) := by
  simp_rw [cut_variation hI hp hs]
  exact ⟨primitive_of_cutoff ampFT ampFT_injective hc hi,fun h N => h.map ((cutoff N).comp ampFT)⟩

end Model
end FLRW
