import Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldPhysical

/-! # Independence of the reference strength on a whole reversal line

At a singular equilibrium, the demanded array is independent of the
reference value of the moving charge. We may choose one new nonzero
reference strength on the entire finite sample, as small as we wish.
This keeps every event and makes its mass at most twice that with
the moving site deleted, provided another charge is active.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldRebase

open Electrostatics Challenge Prepared EventZeros FoldSection FoldControl

set_option autoImplicit false
noncomputable section

open Filter Topology Finset EventModel

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x : Space}

def reset (q : Fin n → ℝ) (i : Fin n) (a : ℝ) (j : Fin n) := if j = i then a else q j

theorem shift (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n) (a t : ℝ) :
    line p (reset q i a) i (q i - a + t) = line p q i t := by
  refine Prod.ext ((Generic.sites ..).trans (Generic.sites ..).symm) ?_
  funext j
  by_cases h : j = i
  · simp [line,Generic.axis,reset,h]
    ring
  simp [line,Generic.axis,reset,h]

theorem same (z : Vanishing p q i x) (a : ℝ) :
    height p (reset q i a) i x = height p q i x := by
  have root := (EventZeros.characterize.mp z).1
  rw [← shift p q i a] at root
  rw [height,(Polar.characterize.mp root).2,shift]
  rfl

theorem remains (z : Vanishing p q i x) (a : ℝ) : Vanishing p (reset q i a) i x := by
  rw [EventZeros.characterize]
  have eq := same z a
  unfold height at eq
  rw [eq]
  exact EventZeros.characterize.mp z

theorem demanded (z : Vanishing p q i x) (a : ℝ) :
    EventPhysical.adjusted p (reset q i a) i x = EventPhysical.adjusted p q i x :=
  congrArg Prod.snd (same z a)

def Other (q : Fin n → ℝ) (i : Fin n) : Prop := ∃ j, j ≠ i ∧ q j ≠ 0

theorem positive (off : ∀ j, x ≠ p j) (act : Other q i) :
    0 < massAt p (reset q i 0) i x := by
  unfold massAt mass
  apply sum_pos'
  · intro j _
    unfold massTerm r2 exactInput
    positivity
  obtain ⟨j,diff,live⟩ := act
  refine ⟨j,mem_univ _,?_⟩
  have d := dist_pos.mpr (off j)
  have a := dist_pos.mpr (off i)
  simp only [reset,if_neg diff,massTerm,r2,exactInput]
  positivity

theorem near (off : ∀ j, x ≠ p j) (act : Other q i) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), massAt p (reset q i a) i x ≤ 2 * massAt p (reset q i 0) i x := by
  have cont : Continuous (fun a => massAt p (reset q i a) i x) := by
    unfold massAt mass
    apply continuous_finsetSum
    intro j _
    by_cases h : j = i <;> simp only [reset,h,if_true,if_false] <;> fun_prop
  have lt : massAt p (reset q i 0) i x < 2 * massAt p (reset q i 0) i x :=
    by linarith [positive off act]
  exact ((cont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
    (gt_mem_nhds lt)).mono fun _ h => le_of_lt h

theorem select (act : Other q i) (T : Finset Space)
    (off : ∀ x ∈ T, ∀ j, x ≠ p j) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ T,
      massAt p (reset q i a) i x ≤ 2 * massAt p (reset q i 0) i x := by
  have all : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x ∈ T,
      massAt p (reset q i a) i x ≤ 2 * massAt p (reset q i 0) i x :=
    (eventually_all_finset T).mpr fun x hx => near (off x hx) act
  have pos : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  exact (pos.and all).exists

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.FoldRebase
