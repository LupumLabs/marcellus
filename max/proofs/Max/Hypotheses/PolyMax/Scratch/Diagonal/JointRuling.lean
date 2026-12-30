import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointFubini

/-! # Generic bias directions avoid differentiably parametrized families of lines

A nonzero net charge makes the intersection with every affine line
finite. Fubini removes an arbitrary differentiable one-parameter family
of such lines, even if the lines intersect each other. At a site one can
use the same argument for neutral configurations.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRuling

open Electrostatics RaySurface RayAtlas RayAngle RayIntegral RayPanels JointCurve
open MeasureTheory Filter Topology Set
open JointFubini

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {F : Plane → Space}
  {D : Set Plane} {S : Set Space}

def rulings (f g : ℝ → Space) :=
  {x | ∃ s t : ℝ, DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ g s ∧
    g s ≠ 0 ∧ f s + t • g s = x}

theorem live (g : ℝ → Space) : MeasurableSet {s | DifferentiableAt ℝ g s ∧ g s ≠ 0} := by
  let U := {s | DifferentiableAt ℝ g s}
  have ct : ContinuousOn g U := fun _ h => h.continuousAt.continuousWithinAt
  obtain ⟨T,op,eq⟩ := continuousOn_iff'.mp ct {0}ᶜ isClosed_singleton.isOpen_compl
  change MeasurableSet (U ∩ g ⁻¹' {0}ᶜ)
  rw [inter_comm,eq]
  exact op.measurableSet.inter (measurableSet_of_differentiableAt ℝ g)

theorem avoid (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (f g : ℝ → Space)
    (small : ∀ s, g s ≠ 0 →
      {t : ℝ | Discriminant.critical p q (f s + t • g s)}.Finite) :
    Absent p q (rulings f g) := by
  let D := {s | DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ g s ∧ g s ≠ 0}
  let F (z : Plane) := f z.1 + z.2 • g z.1
  have m : MeasurableSet D := (measurableSet_of_differentiableAt ℝ f).inter (live g)
  apply JointCurve.mono (sections (F := F) hp hq (m.prod MeasurableSet.univ) ?_ ?_)
  · rintro _ ⟨s,t,u,v,a,rfl⟩
    exact ⟨(s,t),⟨⟨u,v,a⟩,mem_univ _⟩,rfl⟩
  · intro a h
    exact (h.1.1.comp a differentiableAt_fst).add
      (differentiableAt_snd.smul (h.1.2.1.comp a differentiableAt_fst))
  intro s
  by_cases h : s ∈ D
  · exact (small s h.2.2).countable.mono fun _ k => k.2
  exact countable_empty.mono fun _ k => False.elim (h k.1.1)

theorem lines (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (net : (∑ i, q i) ≠ 0) (f g : ℝ → Space) : Absent p q (rulings f g) :=
  avoid hp hq f g fun _ nz => (Discriminant.count_line hp hq net _ nz).1

theorem cone (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (i : Fin n)
    (g : ℝ → Space) : Absent p q (rulings (fun _ => p i) g) :=
  avoid hp hq _ g fun _ _ => (Discriminant.site_line hp hq i _).1

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRuling
