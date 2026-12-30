import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMultiplicity

/-! # Exact list of first fold arrivals for a common merge

A fold enters the list only through an actual initial equilibrium.
The finite set retains both time and position. Each projection is
injective, and all old starts for any entry lie in one fiber of
size at most two.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteStops

open Electrostatics Set
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeletePartition
open JointWeakDeleteFirst JointWeakDeleteGeneric JointWeakDeleteArrival
open JointWeakDeleteMultiplicity JointWeakDeleteIndex
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x : Space}
  {u v : unitInterval × Space}

def Reached (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n)
    (u : unitInterval × Space) :=
  Event p q i j u.1 u.2 ∧ ∃ x, Hits p q i j u.1 u.2 x

theorem unique (r : Ready p q) (d : Directed q i j)
    (a : Hits p q i j u.1 u.2 x) (b : Hits p q i j v.1 v.2 x) : u = v := by
  obtain ⟨h,f⟩ := a
  obtain ⟨_,g⟩ := b
  have same : u.1 = v.1 := by
    have eq : Iio u.1 = Iio v.1 := f.2.symm.trans g.2
    rcases lt_trichotomy u.1 v.1 with l|e|l
    · have bad : u.1 ∈ Iio u.1 := by rw [eq]; exact l
      exact (lt_irrefl u.1 bad).elim
    · exact e
    · have bad : v.1 ∈ Iio v.1 := by rw [← eq]; exact l
      exact (lt_irrefl v.1 bad).elim
  exact Prod.ext same (JointWeakDeleteArrival.equal r d f (same.symm ▸ g))

theorem finite (r : Ready p q) (d : Directed q i j) :
    {u | Reached p q i j u}.Finite := by
  let S := {u | Reached p q i j u}
  choose f hf using fun u : S => u.property.2
  have inside (u : S) : f u ∈ JointWeakDeleteIndex.all p q := by
    obtain ⟨reg,_⟩ := hf u
    exact (member r.prepared.initial).mpr reg.1
  let g : S → JointWeakDeleteIndex.all p q := fun u => ⟨f u,inside u⟩
  have inj : Function.Injective g := by
    intro u v eq
    have e : f u = f v := congrArg Subtype.val eq
    exact Subtype.ext (unique r d (hf u) (e.symm ▸ hf v))
  exact Finite.of_injective g inj

def events (r : Ready p q) (d : Directed q i j) := (finite r d).toFinset

theorem mem (r : Ready p q) (d : Directed q i j) :
    u ∈ events r d ↔ Reached p q i j u := Finite.mem_toFinset _

theorem times (r : Ready p q) (d : Directed q i j) :
    InjOn Prod.fst (events r d : Set (unitInterval × Space)) := by
  rintro ⟨t,y⟩ hy ⟨s,z⟩ hz eq
  change t = s at eq
  subst s
  exact Prod.ext rfl (single r d ((mem r d).mp hy).1 ((mem r d).mp hz).1)

theorem places (r : Ready p q) (d : Directed q i j) :
    InjOn Prod.snd (events r d : Set (unitInterval × Space)) := by
  rintro ⟨t,y⟩ hy ⟨s,z⟩ hz eq
  change y = z at eq
  subst z
  exact Prod.ext (time r d ((mem r d).mp hy).1 ((mem r d).mp hz).1) rfl

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteStops
