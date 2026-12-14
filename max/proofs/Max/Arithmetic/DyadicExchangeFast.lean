import Max.Arithmetic.DyadicExchange

/-! Fraction-free updates for dyadic exchange. Each pass stores one Cramer
vector per candidate. All divisions by the old determinant are exact. -/

namespace Max.Arithmetic.DyadicExchange.Fast

open Matrix InterpolationJetRank

set_option autoImplicit false

variable {n K L : ℕ}

private abbrev Column (n : ℕ) := Fin n → ℤ
private abbrev Candidate (n : ℕ) := Column n × Column n

private structure Table (n : ℕ) where
  basis : Matrix (Fin n) (Fin n) ℤ
  value : ℤ
  candidates : List (Candidate n)

-- Return the pair here so the compiler fills the array before any lookup.
@[noinline] private def store (v c : Column n) : Candidate n :=
  let a := Vector.ofFn c
  (v, fun i => a[i.val])

private lemma store_eq (v c : Column n) : store v c = (v, c) := by
  refine Prod.ext rfl ?_
  funext i
  simp [store]

private def seed (C : List (Column n)) (T : ℕ) : Table n :=
  let s := (2 : ℤ) ^ T
  let t := s ^ (n - 1)
  ⟨guardMatrix n T, s ^ n, C.map fun v => store v (t • v)⟩

private def winner (s : Table n) (i : Fin n) : Candidate n :=
  let incumbent := (s.basis.col i, Pi.single i s.value)
  ((incumbent :: s.candidates).argmin fun x => depth (x.2 i)).getD incumbent

private def refresh (d : ℤ) (i : Fin n) (w v : Candidate n) : Candidate n :=
  store v.1 fun j => if j = i then v.2 i else
    (w.2 i * v.2 j - w.2 j * v.2 i) / d

private def step (s : Table n) (i : Fin n) : Table n :=
  let w := winner s i
  ⟨s.basis.updateCol i w.1, w.2 i, s.candidates.map (refresh s.value i w)⟩

private def candidate (A : Matrix (Fin n) (Fin n) ℤ) (v : Column n) : Candidate n :=
  (v, A.cramer v)

private def table (C : List (Column n)) (A : Matrix (Fin n) (Fin n) ℤ) : Table n :=
  ⟨A, A.det, C.map (candidate A)⟩

private lemma seed_eq (C : List (Column n)) (T : ℕ) :
    seed C T = table C (guardMatrix n T) := by
  unfold table candidate
  simp only [seed, guardMatrix, store_eq, cramer_smul, cramer_one,
    LinearMap.smul_apply, Fintype.card_fin, det_smul, det_one, mul_one]
  rfl

private lemma argmin_map {α β : Type} (f : α → β) (g : β → ℕ∞) (xs : List α) :
    (xs.map f).argmin g = (xs.argmin (g ∘ f)).map f := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.argmin_cons, ih, List.argmin_cons]
    cases l.argmin (g ∘ f) with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Function.comp_apply]
      split <;> rfl

private lemma winner_eq (C : List (Column n)) (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    winner (table C A) i = candidate A (pick C A i) := by
  have h : (A.col i, Pi.single i A.det) = candidate A (A.col i) := by
    rw [candidate, cramer_row_self A (A.col i) i (fun _ => rfl)]
  simp only [winner, table, h, ← List.map_cons, argmin_map, Option.getD_map]
  rfl

private lemma refresh_eq {A : Matrix (Fin n) (Fin n) ℤ} (ha : A.det ≠ 0)
    (i : Fin n) (w v : Column n) :
    refresh A.det i (candidate A w) (candidate A v) = candidate (A.updateCol i w) v := by
  rw [refresh, store_eq]
  refine Prod.ext rfl ?_
  funext j
  change (if j = i then A.cramer v i else
    (A.cramer w i * A.cramer v j - A.cramer w j * A.cramer v i) / A.det) =
      (A.updateCol i w).cramer v j
  have h : (A.updateCol i w).cramer v i = A.cramer v i := by
    rw [cramer_apply, updateCol_idem, cramer_apply]
  split
  · subst j; exact h.symm
  · rename_i hne
    rw [cramer_apply A w i, ← h, ← cramer_swap A v w hne, Int.mul_ediv_cancel_left _ ha]

private lemma step_eq (C : List (Column n)) {A : Matrix (Fin n) (Fin n) ℤ} (ha : A.det ≠ 0)
    (i : Fin n) : step (table C A) i = table C (pivot C A i) := by
  rw [step, winner_eq]
  simp only [table, List.map_map, Function.comp_def, refresh_eq ha]
  rfl

private lemma run_eq (C : List (Column n)) {A : Matrix (Fin n) (Fin n) ℤ} (ha : A.det ≠ 0)
    (order : List (Fin n)) :
    order.foldl step (table C A) = table C (sweep C A order) := by
  induction order generalizing A with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, step_eq C ha]
    apply ih (A := pivot C A i)
    exact (sweep_spec C ha [i]).1

-- No subsequent pivot reads the Cramer vectors after the last exchange.
private def finish (s : Table n) : List (Fin n) → Matrix (Fin n) (Fin n) ℤ × ℤ
  | [] => (s.basis, s.value)
  | [i] =>
    let w := winner s i
    (s.basis.updateCol i w.1, w.2 i)
  | i :: j :: rest => finish (step s i) (j :: rest)

private lemma finish_eq (s : Table n) (order : List (Fin n)) :
    finish s order = let t := order.foldl step s; (t.basis, t.value) := by
  induction order generalizing s with
  | nil => rfl
  | cons i rest ih =>
    cases rest with
    | nil => rfl
    | cons j rest => exact ih (step s i)

/-- The resulting matrix and its determinant. No determinant evaluation is
needed at runtime, including at initialization. -/
def run (C : List (Fin n → ℤ)) (T : ℕ) (order : List (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ × ℤ :=
  finish (seed C T) order

theorem run_spec (C : List (Fin n → ℤ)) (T : ℕ) (order : List (Fin n)) :
    run C T order = let A := sweep C (guardMatrix n T) order; (A, A.det) := by
  rw [run, finish_eq, seed_eq, run_eq C (guard_nonzero n T)]
  rfl

/-- Search one fixed class without evaluating any determinants. -/
def searchBox (g U : ℤ) (rows : Fin n → Row K L) (T : ℕ) :=
  run (box g U rows) T (List.finRange n)

theorem searchBox_spec (g U : ℤ) (rows : Fin n → Row K L) (T : ℕ) :
    searchBox g U rows T = (search g U rows T, (search g U rows T).det) :=
  run_spec _ _ _

theorem searchBox_iff (g U : ℤ) (rows : Fin n → Row K L) (T : ℕ) :
    (2 : ℤ) ^ T ∣ (searchBox g U rows T).2 ↔
    ∀ x y z : Fin n → ℕ, (2 : ℤ) ^ T ∣
      (Matrix.of fun i j => DyadicEvaluation.entry g U (x j) (y j) (z j) (rows i)).det := by
  rw [searchBox_spec]
  exact search_iff g U rows T

end Max.Arithmetic.DyadicExchange.Fast
