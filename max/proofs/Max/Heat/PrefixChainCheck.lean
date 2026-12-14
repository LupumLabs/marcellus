import Max.Heat.PrefixChain

/-! # Deciding nested prefix plans

The evaluator tries both allowed probes at a positive height. At height
zero it can only stop or confirm. A negative result excludes plans in
this class alone, as the fresh leaf example illustrates. -/

namespace Max.PrefixChain

set_option autoImplicit false

-- Build the list before invoking the continuation. This lets kernel
-- reduction share repeated subproblems reached by different histories
-- instead of retaining a different stack of `dropLast` calls for each.
private def withDropLast : List ℕ → (List ℕ → Bool) → Bool
  | [], f | [_], f => f []
  | h :: h' :: hs, f => withDropLast (h' :: hs) fun xs => f (h :: xs)

private theorem withDropLast_eq (hs : List ℕ) (f : List ℕ → Bool) :
    withDropLast hs f = f hs.dropLast := by
  induction hs generalizing f with
  | nil => rfl
  | cons h hs ih =>
    cases hs with
    | nil => rfl
    | cons x xs => rw [withDropLast, ih]; rfl

/-- Try splitting first, then confirming. Both replies must fit the remaining budget. -/
def check : List ℕ → ℕ → Bool
  | hs, 0 => hs.all (· == 0)
  | [], _+1 => true
  | 0 :: hs, k+1 => hs.all (· == 0) ||
      (check hs k && withDropLast (0 :: hs) fun xs => check (0 :: xs) k)
  | (h+1) :: hs, k+1 =>
      (check (h :: hs) k && withDropLast ((h+1) :: hs) fun xs => check (h :: xs) k) ||
      (check hs k && withDropLast ((h+1) :: hs) fun xs => check ((h+1) :: xs) k)

theorem check_iff {hs : List ℕ} {k : ℕ} : check hs k = true ↔ Plan hs k := by
  induction k generalizing hs with
  | zero =>
    simp only [check, List.all_eq_true, beq_iff_eq]
    exact ⟨.stop, fun | .stop zero => zero⟩
  | succ k ih =>
    match hs with
    | [] => exact ⟨fun _ => .stop (by simp), fun _ => rfl⟩
    | 0 :: hs =>
      simp only [check, withDropLast_eq, Bool.or_eq_true, Bool.and_eq_true, ih,
        List.all_eq_true, beq_iff_eq]
      constructor
      · rintro (zero | ⟨no, yes⟩)
        · exact .stop (by simpa using zero)
        · exact .confirm no yes
      · intro p
        cases p with
        | stop zero => exact .inl (by simpa using zero)
        | confirm no yes => exact .inr ⟨no, yes⟩
    | (h+1) :: hs =>
      simp only [check, withDropLast_eq, Bool.or_eq_true, Bool.and_eq_true, ih]
      constructor
      · rintro (⟨no, yes⟩ | ⟨no, yes⟩)
        · exact .split no yes
        · exact .confirm no yes
      · intro p
        cases p with
        | stop zero => exact absurd (zero _ List.mem_cons_self) (Nat.succ_ne_zero _)
        | confirm no yes => exact .inr ⟨no, yes⟩
        | split no yes => exact .inl ⟨no, yes⟩

instance (hs : List ℕ) (k : ℕ) : Decidable (Plan hs k) :=
  decidable_of_iff _ check_iff

/-- The fresh leaf state of `HarmonicLiftThree` admits an unrestricted
nine-probe strategy. A nested plan has to confirm the leaf first. -/
theorem not_fresh : ¬ Plan [0,0,4,5] 9 := by decide +kernel

theorem fresh : Plan [0,0,4,5] 10 := by decide +kernel

theorem not_six_six_ten_ten : ¬ Plan [6,6,10,10] 17 := by decide +kernel

theorem six_six_ten_ten : Plan [6,6,10,10] 18 := by decide +kernel

theorem not_ten_three : ¬ Plan [10,10,10,10] 23 := by decide +kernel

theorem ten_three : Plan [10,10,10,10] 24 := by decide +kernel

end Max.PrefixChain
