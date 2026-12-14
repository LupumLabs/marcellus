import Max.Heat.RollingCapacity
import Max.Heat.RollingSchedule

/-! Recover a positive list by reading the capacity rows backwards.
At fixed h and q the same candidate works for every feasible gap. -/

namespace Max.HarmonicLiftRolling

set_option autoImplicit false

namespace Capacity

/-- Find the first width whose accepted continuation has enough room.
Start at a positive width so zero unambiguously signals failure. -/
def firstWidth (h d : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => if h ≤ d+a then d else firstWidth h (d+1) rest

private theorem firstWidth_le {h d i a : ℕ} {rest : List ℕ}
    (get : rest[i]? = some a) (size : h ≤ d+i+a) :
    ∃ j x, j ≤ i ∧ rest[j]? = some x ∧ firstWidth h d rest = d+j ∧ h ≤ d+j+x := by
  induction rest generalizing d i with
  | nil => simp at get
  | cons x rest ih =>
    rw [firstWidth]
    split
    · exact ⟨0, x, by omega, rfl, rfl, by omega⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at get
      omega
    | succ i =>
      obtain ⟨j, y, le, read, eq, score⟩ :=
        ih (d := d+1) (i := i) get (by omega)
      exact ⟨j+1, y, by omega, read, by omega, by omega⟩

/-- The second projection retains earlier rows in a closure. Advancing
through q rows and reading each back at most once costs O(q²) arithmetic
operations and O(q²) stored naturals, including the reconstruction. -/
def build : ℕ → List ℕ × (ℕ → List ℕ)
  | 0 => ([0], fun _ => [])
  | q+1 =>
    let prev := build q
    (advance q prev.1, fun h =>
      if h = 0 then [] else
      let d := firstWidth h 1 prev.1.tail
      d :: prev.2 (h-d))

theorem build_row (q : ℕ) : (build q).1 = row q := by
  induction q with
  | zero => rfl
  | succ q ih => simp only [build, ih, row]

/-- Rejection only gets easier as the width falls. A first width passing
the successor test is thus no worse than any feasible first width. -/
private theorem firstWidth_fits {h g q : ℕ} (pos : 0 < h)
    (plan : Fits (h+g) h (h+(q+1))) :
    let c := firstWidth h 1 (row q).tail
    1 ≤ c ∧ c ≤ h ∧ c+g+2 ≤ q+1 ∧ h+g ≤ bound (q+1) c ∧
      Fits ((h-c)+c) (h-c) ((h-c)+q) := by
  obtain ⟨d, dp, le, outer, tri, next⟩ := (fits_positive pos).mp plan
  obtain ⟨a, get, size⟩ := fits_iff_capacity.mp next
  have read : (row q).tail[d-1]? = some a := by
    rw [List.getElem?_tail, show d-1+1 = d by omega]
    exact get
  obtain ⟨j, x, small, prev, chosen, score⟩ :=
    firstWidth_le (h := h) (d := 1) read (by omega)
  rw [List.getElem?_tail, Nat.add_comm j] at prev
  dsimp only
  rw [chosen]
  refine ⟨by omega, by omega, by omega, ?_, fits_iff_capacity.mpr ⟨x, prev, by omega⟩⟩
  exact Nat.le_trans tri (Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega)))

theorem build_accepts {h g q : ℕ} (plan : Fits (h+g) h (h+q)) :
    accepts (h+g) h (h+q) ((build q).2 h) = true := by
  induction q generalizing g h with
  | zero =>
    simp only [build, accepts, decide_eq_true_eq]
    generalize hm : h+g = m, hk : h+0 = k at plan
    cases plan <;> omega
  | succ q ih =>
    by_cases zero : h = 0
    · subst h
      simp only [build, ↓reduceIte, accepts, decide_eq_true_eq, true_and]
      generalize hm : 0+g = m, hk : 0+(q+1) = k at plan
      cases plan <;> omega
    have ok := firstWidth_fits (by omega) plan
    simp only [build, build_row, if_neg zero, accepts, Bool.and_eq_true, decide_eq_true_eq]
    generalize firstWidth h 1 (row q).tail = c at ok ⊢
    obtain ⟨cp, le, outer, tri, next⟩ := ok
    refine ⟨⟨cp, le, by omega, by omega, ?_⟩, ?_⟩
    · rw [show h+(q+1)-c-1-h = q+1-1-c by omega, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp tri
    · have tail := ih next
      rwa [show h-c+c = h by omega, show h-c+q = h+(q+1)-c-1 by omega] at tail

end Capacity

/-- Synthesize a list for the specified height, gap and overhead.
A failed replay is conclusive here because the candidate is complete. -/
def synthesize (h g q : ℕ) : Option (List ℕ) :=
  let cs := (Capacity.build q).2 h
  if accepts (h+g) h (h+q) cs then some cs else none

theorem synthesize_accepts {h g q : ℕ} {cs : List ℕ} (ok : synthesize h g q = some cs) :
    accepts (h+g) h (h+q) cs = true := by
  simp only [synthesize] at ok
  split at ok
  · cases ok
    assumption
  · contradiction

theorem synthesize_iff {h g q : ℕ} :
    (∃ cs, synthesize h g q = some cs) ↔ Fits (h+g) h (h+q) := by
  constructor
  · rintro ⟨cs, ok⟩
    exact fits_of_accepts (by omega) (synthesize_accepts ok)
  · intro plan
    exact ⟨_, if_pos (Capacity.build_accepts plan)⟩

theorem synthesize_none_iff {h g q : ℕ} :
    synthesize h g q = none ↔ ¬ Fits (h+g) h (h+q) := by
  rw [← synthesize_iff]
  cases synthesize h g q <;> simp

example : synthesize 0 0 0 = some [] := by decide
example : synthesize 0 1 2 = none := by decide
example : synthesize 0 1 3 = some [] := by decide
example : synthesize 1 3 5 = none := by decide
example : synthesize 1 3 6 = some [1] := by decide
example : synthesize 4 0 7 = some [2,1,1] := by decide

theorem synthesize_100_125 : synthesize 100 0 25 = none :=
  synthesize_none_iff.mpr not_fits_100_125

theorem synthesize_100_126 :
    synthesize 100 0 26 = some [2,9,8,8,7,7,7,6,6,5,5,5,4,3,4,3,3,2,2,2,1,1] := by
  decide +kernel

end Max.HarmonicLiftRolling
