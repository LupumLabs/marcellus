import Mathlib.Data.PNat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reference model of the remesh step certificate checker

`check` is a hand-written reference model of the Rust checker
`max::ledger_step::verify` over the same integer encoding: row-major lists of
integer numerators over one positive denominator. The definitions mirror the
functions of `src/ledger_step/kernel.rs`, and `word` stands for the checked
signed 512-bit words of the Rust replay. The `Replay` section reads off facts
that an accepting run establishes. `Max.LedgerStepReplay` derives positive
semidefiniteness from them, and `Max.LedgerStepCapture.check_spec` relates
`check` to the Charon and Aeneas extraction of the Rust kernel when every
denominator and the weight numerator are nonzero. `Max.LedgerStepCapture.verify_spec`
relates it to the extracted public `verify`, whose `NonZeroU64` fields supply that
condition. The declarations live in the namespace `Max.LedgerStepReplay`.
-/

namespace Max.LedgerStepReplay

set_option autoImplicit false

section Model

/-- Row-major numerators over one positive denominator: Rust `Square` and `Vector`. -/
structure Table where
  numerators : List ℤ
  denominator : ℕ+

/-- One step and its certificate: Rust `Step`. -/
structure Step where
  dimension : ℕ
  gram : Table
  residual : Table
  read : Table
  weightNumerator : ℕ+
  weightDenominator : ℕ+
  coefficientNumerator : ℕ
  coefficientDenominator : ℕ+
  lower : Table
  pivots : Table

/-- Rust `Table`. -/
inductive TableName
  | gram
  | residual
  | read
  | lower
  | pivots
  deriving DecidableEq, Repr

/-- Rust `Error`. -/
inductive Error
  | emptyDimension
  | dimensionLimit (limit actual : ℕ)
  | shape (table : TableName) (expected actual : ℕ)
  | asymmetric (table : TableName) (row column : ℕ)
  | notUnitLower (row column : ℕ)
  | negativePivot (index : ℕ)
  | notDominant (row : ℕ)
  | overflow
  deriving DecidableEq, Repr

/-- Rust `MAX_DIMENSION`. -/
def maxDimension : ℕ := 8

/-- The exclusive magnitude bound of Rust `Word`. Irreducible, so that elaboration never
evaluates it; kernel replay does. -/
@[irreducible] def wordBound : ℕ := 2 ^ 512

/-- Rust `Word`: an integer whose magnitude is below `2 ^ 512`. -/
def word (z : ℤ) : Option ℤ := if z.natAbs < wordBound then some z else none

/-- Rust `Word::mul`. -/
def mul (x y : ℤ) : Option ℤ := word (x * y)

/-- Rust `Word::add`. -/
def add (x y : ℤ) : Option ℤ := word (x + y)

/-- Rust `Word::sub`. -/
def sub (x y : ℤ) : Option ℤ := word (x - y)

/-- Entry `k`, with the default `0` past the end. Shape checks precede every read. -/
def Table.at (t : Table) (k : ℕ) : ℤ := t.numerators.getD k 0

def checkDimension (n : ℕ) : Except Error Unit :=
  if n = 0 then .error .emptyDimension
  else if maxDimension < n then .error (.dimensionLimit maxDimension n)
  else .ok ()

def checkLength (table : TableName) (actual expected : ℕ) : Except Error Unit :=
  if actual = expected then .ok () else .error (.shape table expected actual)

def checkShapes (s : Step) : Except Error Unit := do
  let n := s.dimension
  checkLength .gram s.gram.numerators.length (n * n)
  checkLength .residual s.residual.numerators.length (n * n)
  checkLength .read s.read.numerators.length n
  checkLength .lower s.lower.numerators.length (n * n)
  checkLength .pivots s.pivots.numerators.length n

/-- The first column after `row` where the table differs from its transpose. -/
def asymmetricColumn (t : Table) (n row : ℕ) : Option ℕ :=
  (List.range' (row + 1) (n - (row + 1))).find? fun column =>
    t.at (row * n + column) != t.at (column * n + row)

def checkSymmetric (table : TableName) (t : Table) (n : ℕ) : Except Error Unit :=
  (List.range n).forM fun row =>
    match asymmetricColumn t n row with
    | some column => .error (.asymmetric table row column)
    | none => .ok ()

/-- The first column from the diagonal on where `row` leaves the unit pattern. -/
def upperDefect (lower : Table) (unit : ℤ) (n row : ℕ) : Option ℕ :=
  (List.range' row (n - row)).find? fun column =>
    lower.at (row * n + column) != if column = row then unit else 0

def checkUnitLower (lower : Table) (n : ℕ) : Except Error Unit :=
  (List.range n).forM fun row =>
    match upperDefect lower (lower.denominator : ℕ) n row with
    | some column => .error (.notUnitLower row column)
    | none => .ok ()

def checkPivots (pivots : Table) (n : ℕ) : Except Error Unit :=
  (List.range n).forM fun index =>
    if pivots.at index < 0 then .error (.negativePivot index) else .ok ()

/-- The loop of Rust `product`, from the running product `init`. -/
def productFrom (init : ℤ) (factors : List ℕ) : Option ℤ :=
  factors.foldlM (fun (product : ℤ) (factor : ℕ) => mul product factor) init

def product (factors : List ℕ) : Option ℤ := productFrom 1 factors

/-- Multipliers clearing the denominators: with `K = c_d d_d a_d h_d² a_n g_d`,
`K W = spread D - read h hᵀ - gram G`, and `factor` clears `L diag(d) Lᵀ`. -/
structure Scales where
  spread : ℤ
  read : ℤ
  gram : ℤ
  factor : ℤ
  clear : ℤ

def scales (s : Step) : Option Scales := do
  let an : ℕ := s.weightNumerator
  let ad : ℕ := s.weightDenominator
  let cn : ℕ := s.coefficientNumerator
  let cd : ℕ := s.coefficientDenominator
  let gd : ℕ := s.gram.denominator
  let dd : ℕ := s.residual.denominator
  let hd : ℕ := s.read.denominator
  let spread ← product [2, cn, ad, hd, hd, an, gd]
  let read ← product [an, an, cd, dd, gd]
  let gram ← product [ad, ad, cd, dd, hd, hd]
  let factor ← product [s.lower.denominator, s.lower.denominator, s.pivots.denominator]
  let clear ← product [cd, dd, ad, hd, hd, an, gd]
  pure ⟨spread, read, gram, factor, clear⟩

/-- The body of the loop of Rust `factor_entry`. -/
def factorStep (s : Step) (row column : ℕ) (sum : ℤ) (k : ℕ) : Option ℤ := do
  let term ← mul (s.lower.at (row * s.dimension + k)) (s.pivots.at k)
  let term ← mul term (s.lower.at (column * s.dimension + k))
  add sum term

/-- The numerator of `(L diag(d) Lᵀ) row column` over `l_d² p_d`. -/
def factorEntry (s : Step) (row column : ℕ) : Option ℤ :=
  (List.range s.dimension).foldlM (factorStep s row column) 0

/-- The numerator of `E row column` over `K l_d² p_d`. -/
def residualEntry (s : Step) (sc : Scales) (row column : ℕ) : Option ℤ := do
  let entry := row * s.dimension + column
  let spread ← mul sc.spread (s.residual.at entry)
  let read ← mul sc.read (s.read.at row)
  let read ← mul read (s.read.at column)
  let gram ← mul sc.gram (s.gram.at entry)
  let form ← sub spread read
  let form ← sub form gram
  let form ← mul sc.factor form
  let square ← factorEntry s row column
  let square ← mul sc.clear square
  sub form square

def residualRow (s : Step) (sc : Scales) (row : ℕ) : Option (List ℤ) :=
  (List.range s.dimension).mapM (residualEntry s sc row)

/-- The slack loop of Rust `dominant` over the remaining columns. -/
def dominantFrom (entries : List ℤ) (row : ℕ) : List ℕ → ℤ → Option Bool
  | [], _ => some true
  | column :: rest, slack =>
    if column = row then dominantFrom entries row rest slack
    else
      match sub slack |entries.getD column 0| with
      | none => none
      | some next => if next < 0 then some false else dominantFrom entries row rest next

def dominant (entries : List ℤ) (n row : ℕ) : Option Bool :=
  let slack := entries.getD row 0
  if slack < 0 then some false else dominantFrom entries row (List.range n) slack

def checkRows (s : Step) (sc : Scales) : Except Error Unit :=
  (List.range s.dimension).forM fun row =>
    match residualRow s sc row with
    | none => .error .overflow
    | some entries =>
      match dominant entries s.dimension row with
      | some true => .ok ()
      | some false => .error (.notDominant row)
      | none => .error .overflow

/-- Rust `kernel::check`. -/
def check (s : Step) : Except Error Unit := do
  checkDimension s.dimension
  checkShapes s
  checkSymmetric .gram s.gram s.dimension
  checkSymmetric .residual s.residual s.dimension
  checkUnitLower s.lower s.dimension
  checkPivots s.pivots s.dimension
  match scales s with
  | none => .error .overflow
  | some sc => checkRows s sc

end Model

section Replay

/-! Facts an accepting run establishes, read off the model. -/

theorem bind_ok {α : Type} {x : Except Error Unit} {g : Unit → Except Error α} {a : α}
    (h : (x >>= g) = .ok a) : x = .ok () ∧ g () = .ok a := by
  rcases x with e | ⟨⟩
  · cases h
  · exact ⟨rfl, h⟩

theorem forM_ok {α : Type} (f : α → Except Error Unit) :
    ∀ l : List α, l.forM f = .ok () → ∀ x ∈ l, f x = .ok ()
  | [], _, _, hx => absurd hx List.not_mem_nil
  | a :: l, h, x, hx => by
    obtain ⟨first, rest⟩ := bind_ok (g := fun _ => l.forM f) h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact first
    · exact forM_ok f l rest x hx

theorem eq_of_word {z w : ℤ} (h : word z = some w) : w = z := by
  unfold word at h
  split_ifs at h
  exact (Option.some.inj h).symm

theorem symmetric_of_check {table : TableName} {t : Table} {n : ℕ}
    (h : checkSymmetric table t n = .ok ()) {i j : ℕ} (hi : i < n) (hj : j < n) :
    t.at (i * n + j) = t.at (j * n + i) := by
  have upper : ∀ i j, i < j → j < n → t.at (i * n + j) = t.at (j * n + i) := by
    intro i j hij hj
    have row := forM_ok _ _ h i (List.mem_range.mpr (hij.trans hj))
    have none : asymmetricColumn t n i = none := by
      split at row
      · cases row
      · assumption
    rw [asymmetricColumn, List.find?_eq_none] at none
    simpa using none j (List.mem_range'_1.mpr ⟨hij, by omega⟩)
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact upper i j hij hj
  · rfl
  · exact (upper j i hij hi).symm

theorem pivot_nonneg_of_check {p : Table} {n : ℕ} (h : checkPivots p n = .ok ()) {k : ℕ}
    (hk : k < n) : 0 ≤ p.at k := by
  have step := forM_ok _ _ h k (List.mem_range.mpr hk)
  by_contra negative
  rw [if_pos (not_le.mp negative)] at step
  cases step

theorem productFrom_eq {init p : ℤ} {factors : List ℕ} (h : productFrom init factors = some p) :
    p = init * (factors.map fun f : ℕ => (f : ℤ)).prod := by
  induction factors generalizing init with
  | nil => simpa [productFrom, eq_comm] using h
  | cons f fs ih =>
    unfold productFrom at h
    rw [List.foldlM_cons] at h
    cases hq : mul init f with
    | none => rw [hq] at h; cases h
    | some q =>
      rw [hq] at h
      have rest : productFrom q fs = some p := h
      rw [ih rest, eq_of_word hq]
      simp [mul_assoc]

theorem scales_eq {s : Step} {sc : Scales} (h : scales s = some sc) :
    sc.spread = 2 * (s.coefficientNumerator : ℤ) * (s.weightDenominator : ℕ) *
        (s.read.denominator : ℕ) * (s.read.denominator : ℕ) * (s.weightNumerator : ℕ) *
        (s.gram.denominator : ℕ) ∧
      sc.read = ((s.weightNumerator : ℕ) : ℤ) * (s.weightNumerator : ℕ) *
        (s.coefficientDenominator : ℕ) * (s.residual.denominator : ℕ) *
        (s.gram.denominator : ℕ) ∧
      sc.gram = ((s.weightDenominator : ℕ) : ℤ) * (s.weightDenominator : ℕ) *
        (s.coefficientDenominator : ℕ) * (s.residual.denominator : ℕ) *
        (s.read.denominator : ℕ) * (s.read.denominator : ℕ) ∧
      sc.factor = ((s.lower.denominator : ℕ) : ℤ) * (s.lower.denominator : ℕ) *
        (s.pivots.denominator : ℕ) ∧
      sc.clear = ((s.coefficientDenominator : ℕ) : ℤ) * (s.residual.denominator : ℕ) *
        (s.weightDenominator : ℕ) * (s.read.denominator : ℕ) * (s.read.denominator : ℕ) *
        (s.weightNumerator : ℕ) * (s.gram.denominator : ℕ) := by
  simp only [scales, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨spread, hs, read, hr, gram, hg, factor, hf, clear, hc, rfl⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [productFrom_eq hs]; simp [mul_assoc]
  · rw [productFrom_eq hr]; simp [mul_assoc]
  · rw [productFrom_eq hg]; simp [mul_assoc]
  · rw [productFrom_eq hf]; simp [mul_assoc]
  · rw [productFrom_eq hc]; simp [mul_assoc]

/-- `L row k * d k * L column k` in numerators. -/
def factorTerm (s : Step) (row column k : ℕ) : ℤ :=
  s.lower.at (row * s.dimension + k) * s.pivots.at k * s.lower.at (column * s.dimension + k)

theorem foldlM_factorStep {s : Step} {row column : ℕ} :
    ∀ (l : List ℕ) (init v : ℤ), l.foldlM (factorStep s row column) init = some v →
      v = init + (l.map (factorTerm s row column)).sum
  | [], init, v, h => by simpa [eq_comm] using h
  | k :: l, init, v, h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨next, hnext, rest⟩ := h
    simp only [factorStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at hnext
    obtain ⟨t₁, h₁, t₂, h₂, h₃⟩ := hnext
    rw [foldlM_factorStep l next v rest, eq_of_word h₃, eq_of_word h₂, eq_of_word h₁]
    simp [factorTerm, add_assoc]

/-- The exact numerator of `E row column` over `K l_d² p_d`. -/
def residualInt (s : Step) (sc : Scales) (row column : ℕ) : ℤ :=
  sc.factor * (sc.spread * s.residual.at (row * s.dimension + column) -
      sc.read * s.read.at row * s.read.at column -
      sc.gram * s.gram.at (row * s.dimension + column)) -
    sc.clear * ((List.range s.dimension).map (factorTerm s row column)).sum

theorem residualEntry_eq {s : Step} {sc : Scales} {row column : ℕ} {v : ℤ}
    (h : residualEntry s sc row column = some v) : v = residualInt s sc row column := by
  simp only [residualEntry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t₁, h₁, t₂, h₂, t₃, h₃, t₄, h₄, t₅, h₅, t₆, h₆, t₇, h₇, t₈, h₈, t₉, h₉, h₁₀⟩ := h
  have square := foldlM_factorStep _ _ _ h₈
  rw [eq_of_word h₁₀, eq_of_word h₉, eq_of_word h₇, eq_of_word h₆, eq_of_word h₅, eq_of_word h₄,
    eq_of_word h₃, eq_of_word h₂, eq_of_word h₁, square, residualInt]
  ring

theorem mapM_getD {f : ℕ → Option ℤ} :
    ∀ {l : List ℕ} {out : List ℤ}, l.mapM f = some out →
      ∀ k (hk : k < l.length), f l[k] = some (out.getD k 0)
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | a :: l, out, h, k, hk => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases k with
    | zero => simpa using hb
    | succ k => simpa using mapM_getD hbs k (by simpa using hk)

theorem dominantFrom_sum {entries : List ℤ} {row : ℕ} :
    ∀ (l : List ℕ) (slack : ℤ), 0 ≤ slack → dominantFrom entries row l slack = some true →
      (l.map fun j => if row = j then 0 else |entries.getD j 0|).sum ≤ slack
  | [], _, nonneg, _ => by simpa using nonneg
  | c :: rest, slack, nonneg, h => by
    unfold dominantFrom at h
    by_cases hc : c = row
    · rw [if_pos hc] at h
      simpa [hc.symm] using dominantFrom_sum rest slack nonneg h
    · rw [if_neg hc] at h
      cases hs : sub slack |entries.getD c 0| with
      | none => rw [hs] at h; cases h
      | some next =>
        rw [hs] at h
        simp only at h
        split_ifs at h with negative
        · cases h
        · have tail := dominantFrom_sum rest next (not_lt.mp negative) h
          have hnext := eq_of_word hs
          simp only [List.map_cons, List.sum_cons, if_neg (Ne.symm hc)]
          linarith

theorem dominant_sum {entries : List ℤ} {n row : ℕ} (h : dominant entries n row = some true) :
    ((List.range n).map fun j => if row = j then 0 else |entries.getD j 0|).sum ≤
      entries.getD row 0 := by
  unfold dominant at h
  simp only at h
  split_ifs at h with negative
  · cases h
  · exact dominantFrom_sum _ _ (not_lt.mp negative) h

theorem rows_of_check {s : Step} {sc : Scales} (h : checkRows s sc = .ok ()) {row : ℕ}
    (hrow : row < s.dimension) :
    ∃ entries, residualRow s sc row = some entries ∧
      dominant entries s.dimension row = some true := by
  have step := forM_ok _ _ h row (List.mem_range.mpr hrow)
  split at step
  · cases step
  · rename_i entries hentries
    split at step
    · exact ⟨entries, hentries, by assumption⟩
    · cases step
    · cases step

theorem facts_of_check {s : Step} (h : check s = .ok ()) :
    checkSymmetric .gram s.gram s.dimension = .ok () ∧
      checkSymmetric .residual s.residual s.dimension = .ok () ∧
      checkPivots s.pivots s.dimension = .ok () ∧
      ∃ sc, scales s = some sc ∧ checkRows s sc = .ok () := by
  unfold check at h
  obtain ⟨-, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := bind_ok h
  obtain ⟨gram, h⟩ := bind_ok h
  obtain ⟨residual, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := bind_ok h
  obtain ⟨pivots, h⟩ := bind_ok h
  refine ⟨gram, residual, pivots, ?_⟩
  split at h
  · cases h
  · exact ⟨_, by assumption, h⟩

end Replay

end Max.LedgerStepReplay
