import Max.Hypotheses.PolyMax.ComplexRoots.Branch
import Max.Hypotheses.PolyMax.ComplexRoots.Projection

/-! # Cofinite persistence of a finite list of simple roots

The branches are local. Projection continues the count along the
pencil without requiring a global labeling or compact fibers. -/

namespace Max.Hypotheses.PolyMax.ComplexRoots

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {ι J : Type} [Fintype ι] [Fintype J]
    {F : ℂ → Vec ι → Vec ι} {t : ℂ} {z : J → Vec ι}

section Local

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  {G : A → Vec ι → Vec ι} {a : A}

private theorem local_list (joint : ∀ w, AnalyticAt ℂ (Function.uncurry G) w) {c : Pairs J → ι} (sep : Separates c z)
    (roots : ∀ j, Simple (G a) (z j)) :
    ∃ g : J → A → Vec ι, (∀ j, g j a = z j) ∧ (∀ j, AnalyticAt ℂ (g j) a) ∧
      ∀ᶠ u in 𝓝 a, Separates c (fun j => g j u) ∧ ∀ j, Simple (G u) (g j u) := by
  choose g base an sol _ using fun j => (roots j).local_branch joint
  refine ⟨g,base,an,Eventually.and ?_ (eventually_all.mpr sol)⟩
  apply eventually_all.mpr
  intro p
  have cont (j) : ContinuousAt (fun u => g j u (c p)) a :=
    (continuous_apply _).continuousAt.comp (an j).continuousAt
  apply ((cont _).ne_iff_eventually_ne (cont _)).mp
  simpa only [base] using sep p

/-- Continue distinct simple roots simultaneously in a neighborhood. -/
theorem Simple.branches (joint : ∀ w, AnalyticAt ℂ (Function.uncurry G) w) (inj : Function.Injective z)
    (roots : ∀ j, Simple (G a) (z j)) :
    ∃ g : J → A → Vec ι, (∀ j, g j a = z j) ∧ (∀ j, AnalyticAt ℂ (g j) a) ∧
      ∀ᶠ u in 𝓝 a, Function.Injective (fun j => g j u) ∧ ∀ j, Simple (G u) (g j u) := by
  obtain ⟨c,sep⟩ := separates_of_injective inj
  obtain ⟨g,base,an,reg⟩ := local_list joint sep roots
  exact ⟨g,base,an,reg.mono fun _ h => ⟨h.1.injective,h.2⟩⟩

end Local

/-- Continue distinct simple roots simultaneously in a neighborhood. -/
theorem Pencil.branches (pol : Pencil F) (inj : Function.Injective z)
    (roots : ∀ j, Simple (F t) (z j)) :
    ∃ g : J → ℂ → Vec ι, (∀ j, g j t = z j) ∧ (∀ j, AnalyticAt ℂ (g j) t) ∧
      ∀ᶠ u in 𝓝 t, Function.Injective (fun j => g j u) ∧ ∀ j, Simple (F u) (g j u) :=
  Simple.branches pol.analytic inj roots

/-- Outside a finite exceptional set, at least the initial number of
distinct simple roots occurs. -/
theorem continuation (pol : Pencil F) (inj : Function.Injective z)
    (roots : ∀ j, Simple (F t) (z j)) :
    ∀ᶠ u : ℂ in cofinite, ∃ w : J → Vec ι, Function.Injective w ∧
      ∀ j, Simple (F u) (w j) := by
  obtain ⟨c,sep⟩ := separates_of_injective inj
  obtain ⟨g,_,_,reg⟩ := local_list pol.analytic sep roots
  have fin := pol.projection c (infinite_of_mem_nhds t
    (reg.mono fun u h => ⟨fun j => g j u,h⟩))
  filter_upwards [fin.eventually_cofinite_notMem] with u hu
  obtain ⟨w,hw,h⟩ := (Set.notMem_compl_iff.mp hu)
  exact ⟨w,hw.injective,h⟩

end
end Max.Hypotheses.PolyMax.ComplexRoots
