import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionBound
import Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionResponse

/-! # Exact continuation off the coalescing pole

The rationalized equation agrees locally with the physical field
at every pole-free observation. Therefore its parameterized implicit
branches preserve regularity for the physical arrays as well.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionBranches

open Challenge (mem_iff encard_of_injection equilibria)
open Electrostatics Challenge.Record FusionData FusionOuter Filter Topology Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {x : Space} {i : Fin n} {a : Data n}

theorem continuous (i j) : Continuous (fun a : Data n => sites a i j) := by
  cases j using Fin.cases with
  | zero => simp only [sites,shift_zero]; fun_prop
  | succ j => simp only [sites,shift_succ]; fun_prop

theorem near (he : a.2.2.1 ≠ 0) (off : ∀ j, x ≠ sites a i j) :
    field (sites a i) (load a i) =ᶠ[𝓝 x] total i a := by
  have all : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ sites a i j :=
    eventually_all.mpr fun j => isOpen_ne.mem_nhds (off j)
  filter_upwards [all] with y hy
  have ne : y-a.1 i-a.2.2.1 • a.2.2.2 ≠ 0 := by rw [sub_sub,sub_ne_zero]; exact hy 0
  have diff := FusionOuter.diff he (sub_ne_zero.mpr (show y ≠ a.1 i from hy i.succ)) ne
  rw [sites,load,shift_field,diff]
  rfl

theorem branch (reg : Nondegenerate p q x) (i : Fin n) :
    ∃ g : Data n → Space, g (base p q) = x ∧ ContinuousAt g (base p q) ∧
      (∀ᶠ a in 𝓝 (base p q), a.2.2.1 ≠ 0 → Nondegenerate (sites a i) (load a i) (g a)) ∧
      ∀ᶠ z in 𝓝 (base p q,x), Hit z.1 i z.2 → g z.1 = z.2 := by
  obtain ⟨g,hg,hc,good,uniq⟩ := JetPersistence.persistence_unique_at (F := total i)
    (FusionOuter.smooth reg.1.1 q i) (by rw [initial]; exact reg.1.2)
    (by rw [initial]; exact reg.2)
  refine ⟨g,hg,hc,?_,uniq.mono fun _ h hit => h.mp (FusionOuter.zero hit)⟩
  have off : ∀ᶠ a in 𝓝 (base p q), ∀ j, g a ≠ sites a i j := by
    refine eventually_all.mpr fun j => (hc.ne_iff_eventually_ne (continuous i j).continuousAt).mp ?_
    rw [hg]
    cases j using Fin.cases with
    | zero => simpa [sites,base] using reg.1.1 i
    | succ j => exact reg.1.1 j
  filter_upwards [good,off] with a ok away he
  have eq := near he away
  exact ⟨⟨away,eq.eq_of_nhds.trans ok.1⟩,by rw [eq.fderiv_eq]; exact ok.2⟩

theorem lower (fin : {x | Equilibrium p q x}.Finite)
    (reg : ∀ x, Equilibrium p q x → Nondegenerate p q x) (i : Fin n) :
    ∀ᶠ a in 𝓝 (base p q), a.2.2.1 ≠ 0 →
      {x | Equilibrium p q x}.encard ≤ (equilibria (load a i) (sites a i)).encard := by
  let S := {x | Equilibrium p q x}
  letI : Finite S := finite_coe_iff.mpr fin
  choose f h c g _ using fun x : S => branch (reg _ x.property) i
  have inj := eventually_injective_family c
    (by simpa only [h] using (Subtype.val_injective (p := fun x => x ∈ S)))
  filter_upwards [inj,eventually_all.mpr g] with a distinct pass he
  exact encard_of_injection distinct (fun j => mem_iff.mpr (pass j he).1)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Cascade.FusionBranches
