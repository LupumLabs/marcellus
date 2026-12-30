import Max.Hypotheses.PolyMax.Scratch.SignSpread.Prepared
import Max.Hypotheses.PolyMax.Height.Open

/-! # Density at every array, including coincident sites

First leave the exceptional polynomial for the simultaneous signed
chamber. Inside that open set impose general position, then the two
boundary nonvanishing conditions. The full measure reversal tests
meet this last open set. In particular the reference array may have
zero strengths, repeated sites or singular equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.GenericDense

open Electrostatics Challenge Chamber Height MeasureTheory Filter Topology

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

theorem fresh (hn : 0 < n) (A : Path.P n) :
    ∃ᶠ B in 𝓝 A, AllGood (parameters B.1 B.2) := by
  obtain ⟨P,ne,_,_,good⟩ := polynomial hn
  have near : Tendsto (fun z => (positions z,charges z)) (𝓝 (parameters A.1 A.2))
      (𝓝 A) := (continuous_positions.prodMk continuous_charges).tendsto _
  apply near.frequently
  exact (frequently_ne ne _).mono fun z hz => by simpa using good z hz

theorem stable {A : Path.P n} (g : AllGood (parameters A.1 A.2)) :
    ∀ᶠ B in 𝓝 A, AllGood (parameters B.1 B.2) := by
  have c : Continuous (fun B : Path.P n => parameters B.1 B.2) := by
    refine continuous_pi fun ⟨i,k⟩ => ?_
    cases k with
    | none => exact (continuous_apply i).comp continuous_snd
    | some j =>
      exact (EuclideanSpace.proj j).continuous.comp ((continuous_apply i).comp continuous_fst)
  exact ((c.tendsto A).eventually g.near).mono fun _ h => h.1

theorem position (hn : 0 < n) (A : Path.P n) :
    ∃ᶠ B in 𝓝 A, GeneralPosition B.1 ∧ AllGood (parameters B.1 B.2) := by
  rw [← frequently_frequently_nhds]
  refine (fresh hn A).mono fun B good => ?_
  have near : Tendsto (fun p => (p,B.2)) (𝓝 B.1) (𝓝 B) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have pos : ∃ᶠ C in 𝓝 B, GeneralPosition C.1 := by
    apply near.frequently
    exact (GeneralPosition.frequently_rational B.1).mono fun _ h => h.1
  exact pos.and_eventually (stable (A := B) good)

theorem boundary (hn : 2 ≤ n) (A : Path.P n) :
    ∃ᶠ B in 𝓝 A, Residual.Clear B.1 B.2 ∧ GeneralPosition B.1 ∧
      AllGood (parameters B.1 B.2) := by
  rw [← frequently_frequently_nhds]
  refine (position (by omega) A).mono ?_
  rintro B ⟨pos,g⟩
  have near : Tendsto (fun q => (B.1,q)) (𝓝 B.2) (𝓝 B) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hit := mem_closure_iff_frequently.mp (Residual.dense hn g.good.injective B.2)
  exact near.frequently ((hit.and_eventually (near.eventually (stable g))).mono
    fun _ h => ⟨h.1,pos,h.2⟩)

theorem full (hn : 4 ≤ n) (A : Path.P n) :
    ∃ᶠ B in 𝓝 A, Prepared.Data B.1 B.2 ∧ GeneralPosition B.1 ∧
      AllGood (parameters B.1 B.2) := by
  letI := Folds.volume_haar n
  have hn' : 2 ≤ n := by omega
  have rich := Measure.dense_of_ae (μ := volume)
    ((Generic.ae_simple hn').and ((Generic.ae_regular hn').and
      (AxisAvoid.generic (by omega : 3 ≤ n))))
  rw [← frequently_frequently_nhds]
  refine (boundary hn' A).mono ?_
  rintro B ⟨clear,pos,g⟩
  have near := (Residual.stable g.good.injective clear).and
    ((continuousAt_fst.eventually (ChamberShift.stable pos)).and (stable g))
  refine ((mem_closure_iff_frequently.mp (rich B)).and_eventually near).mono ?_
  rintro C ⟨⟨sm,reg,avoid⟩,ok,gp,all⟩
  have main := all.good
  refine ⟨⟨main.injective,main.active,ok,main.regular,?_,
    sm main.injective main.active (.inl (gp.span hn)),reg main.active,avoid main.active⟩,gp,all⟩
  intro i
  have final : Good (parameters C.1 (Transport.move C.2 i 1)) := by
    apply allGood_iff.mp all
    intro j
    rw [Transport.finish,charges_parameters]
    by_cases ne : j = i
    · subst j
      rw [Function.update_self,abs_neg]
    rw [Function.update_of_ne ne]
  exact final.regular

theorem nearby (hn : 4 ≤ n) (A : Path.P n) :
    ∃ᶠ B in 𝓝 A, Prepared.Data B.1 B.2 ∧ GeneralPosition B.1 :=
  (full hn A).mono fun _ h => ⟨h.1,h.2.1⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.GenericDense
