import Navier.RK3Capture.RateGrid

/-! Move the upper wall terms to their owners in the staggered row traversal. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Finset

namespace Viscous

variable {A C : Type} [DecidableEq A] {m : Mesh A C} (w : Walls m)

/-- The preceding face along a normal cannot itself be pinned. -/
def Isolated : Prop := ∀ a i, w.cut a i → ¬w.cut a (m.prev a i)

theorem box_isolated (n : A → ℕ) [∀ a, NeZero (n a)] (g : A → ℝ)
    (walled : A → Bool) (width : ∀ a, 3 ≤ n a) : Isolated (box n g walled) := by
  intro a i cut
  simp [box] at cut
  have zero := cut.2
  have live : (1 : Fin (n a)) ≠ 0 := by
    rw [Ne, Fin.one_eq_zero_iff]
    have := width a
    omega
  have coord : (cartesian n g).prev a i a = -1 := by
    change i a + -(Pi.single a (1 : Fin (n a)) : Cell n) a = -1
    rw [zero, Pi.single_eq_same, zero_add]
  simp [box, coord, live]

variable (ends : Ends A) (u : A → C → ℝ)

/-- A moving face sees its lower neighbor unless the lower wall
supplies a tangential ghost. -/
def lower (a b : A) (i : C) : List Visit :=
  if w.cut a i then []
  else if w.cut b i then [wall (ends b).1 a (m.g b) (u a i)]
  else [⟨.interior, m.g b, u a i, u a (m.prev b i)⟩]

/-- Only the last moving face along a walled axis adds an upper link. -/
def upper (a b : A) (i : C) : List Visit :=
  if w.cut a i then []
  else if w.cut b (m.next b i) then
    if a = b then [⟨.normal, m.g b, u a i, 0⟩]
    else [wall (ends b).2 a (m.g b) (u a i)]
  else []

theorem by_owner (edges : Isolated w) (a b : A) (i : C) :
    linkVisits w ends u a b i =
      lower w ends u a b i ++ upper w ends u a b (m.prev b i) := by
  have back : m.next b (m.prev b i) = i := (m.next b).apply_symm_apply i
  by_cases same : a = b
  · subst b
    by_cases cut : w.cut a i
    · simp [linkVisits, lower, upper, back, cut, edges a i cut]
    · simp [linkVisits, lower, upper, back, cut]
  have across := w.transverse b a (Ne.symm same) i
  by_cases fixed : w.cut a i
  · simp [linkVisits, lower, upper, same, fixed, across]
  by_cases cut : w.cut b i <;>
    simp [linkVisits, lower, upper, same, fixed, across, cut, back]

private theorem separate {ι : Type} (xs : List ι) (f g : ι → List Visit) :
    (xs.flatMap fun i => f i ++ g i).Perm (xs.flatMap f ++ xs.flatMap g) := by
  induction xs with
  | nil => exact .refl _
  | cons i xs ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    apply List.Perm.append_left
    apply (ih.append_left (g i)).trans
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := g i) (l₂ := xs.flatMap f)).append_right (xs.flatMap g))

variable [Fintype A] [Fintype C]

private def prevLink (mesh : Mesh A C) : Equiv.Perm (A × A × C) where
  toFun := fun (a, b, i) => (a, b, mesh.prev b i)
  invFun := fun (a, b, i) => (a, b, mesh.next b i)
  left_inv := by rintro ⟨_, b, i⟩; simp [Mesh.prev]
  right_inv := by rintro ⟨_, b, i⟩; simp [Mesh.prev]

private theorem reindex {ι : Type} [Fintype ι] (e : Equiv.Perm ι) (f : ι → List Visit) :
    (univ.toList.flatMap fun i => f (e i)).Perm (univ.toList.flatMap f) := by
  rw [← List.flatMap_map]
  apply List.Perm.flatMap_right
  rw [List.perm_ext_iff_of_nodup (univ.nodup_toList.map e.injective) univ.nodup_toList]
  intro i
  exact iff_of_true (List.mem_map.mpr ⟨e.symm i, by simp, e.apply_symm_apply i⟩) (by simp)

def movingFaces : List Visit :=
  (univ : Finset (A × A × C)).toList.flatMap fun (a, b, i) =>
    lower w ends u a b i ++ upper w ends u a b i

/-- Reassign the upper visits to their moving face. This permutes
records with both endpoints intact, before any pricing or arithmetic. -/
theorem owners (edges : Isolated w) :
    (grid w ends u).Perm (movingFaces w ends u) := by
  let xs := (univ : Finset (A × A × C)).toList
  let down := fun p : A × A × C => lower w ends u p.1 p.2.1 p.2.2
  let up := fun p : A × A × C => upper w ends u p.1 p.2.1 p.2.2
  have links : grid w ends u = xs.flatMap fun i => down i ++ up (prevLink m i) := by
    simp only [grid, by_owner w ends u edges]
    rfl
  rw [links]
  exact (separate xs down (fun i => up (prevLink m i))).trans
    (((reindex (prevLink m) up).append_left _).trans (separate xs down up).symm)

theorem covered {layers : List Layer} (edges : Isolated w)
    (adapter : (visits layers).Perm (movingFaces w ends u)) : Covered w ends u layers :=
  adapter.trans (owners w ends u edges).symm

end Viscous

/-- info: 'Navier.RK3Capture.Viscous.box_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.box_isolated

/-- info: 'Navier.RK3Capture.Viscous.owners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.owners

/-- info: 'Navier.RK3Capture.Viscous.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.covered

end
end Navier.RK3Capture
