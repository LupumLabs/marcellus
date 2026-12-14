import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.DropRight
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring

/-! # Executable rational polynomial coefficients -/

namespace Max

set_option autoImplicit false

/-- Dense coefficients in increasing order. The executable arithmetic keeps
trailing zeros until testing the exact identity. -/
abbrev RationalPolynomial := List ℚ

namespace RationalPolynomial

def eval {F : Type*} [Field F] (p : RationalPolynomial) (x : F) : F :=
  match p with
  | [] => 0
  | c :: tail => (c : F) + x * eval tail x

def add : RationalPolynomial → RationalPolynomial → RationalPolynomial
  | [], q => q
  | p, [] => p
  | c :: p, d :: q => (c + d) :: add p q

private def addLoop : RationalPolynomial → RationalPolynomial → RationalPolynomial → RationalPolynomial
  | [], q, acc => acc.reverseAux q
  | p, [], acc => acc.reverseAux p
  | c :: p, d :: q, acc => addLoop p q ((c + d) :: acc)

private theorem addLoop_eq (p q acc : RationalPolynomial) :
    addLoop p q acc = acc.reverseAux (add p q) := by
  induction p generalizing q acc with
  | nil => rfl
  | cons c p ih =>
    cases q with
    | nil => rfl
    | cons d q => simp only [addLoop, add, ih, List.reverseAux_cons]

private def addTR (p q : RationalPolynomial) : RationalPolynomial := addLoop p q []

@[csimp] private theorem add_eq_addTR : @add = @addTR := by
  funext p q
  exact (addLoop_eq p q []).symm

def scale (c : ℚ) (p : RationalPolynomial) : RationalPolynomial := p.map (c * ·)

def sub (p q : RationalPolynomial) : RationalPolynomial := add p (scale (-1) q)

-- Lean compiles the right fold and repetition to accumulator loops.
def mul (p q : RationalPolynomial) : RationalPolynomial :=
  p.foldr (fun c acc => add (scale c q) (0 :: acc)) []

def pow (p : RationalPolynomial) (n : ℕ) : RationalPolynomial :=
  Nat.repeat (fun acc => mul acc p) n [1]

def sum (ps : List RationalPolynomial) : RationalPolynomial := ps.foldr add []

/-- Count one unit per convolution row and two per pair of coefficient slots.
Each right slot in the row uses one rational multiplication and at most one
rational addition. -/
def convolutionWork (leftLength rightLength : ℕ) : ℕ :=
  leftLength * (1 + 2 * rightLength)

/-- Charge all multiplication calls in a power at the largest predicted
length of an accumulator. -/
def powerConvolutionWork (coefficientLength degree : ℕ) : ℕ :=
  degree * convolutionWork (1 + degree * coefficientLength) coefficientLength

/-! Width-checked arithmetic for replay. Callers preflight the dense lengths
and exponents. Each rational operation uses admitted operands and checks the
result before passing it to another operation. -/

def coefficientFits (bits : ℕ) (q : ℚ) : Bool :=
  decide (q.num.natAbs.size ≤ bits) && decide (q.den.size ≤ bits)

def checkCoefficient (bits : ℕ) (q : ℚ) : Option ℚ :=
  if coefficientFits bits q then some q else none

theorem checkCoefficient_eq {bits : ℕ} {q out : ℚ}
    (h : checkCoefficient bits q = some out) : out = q := by
  unfold checkCoefficient at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

theorem foldrM_eq_foldr_of_some {α β : Type*} {step : α → β → Option β}
    (op : α → β → β) (exactStep : ∀ a b out, step a b = some out → out = op a b)
    {xs : List α} {init out : β} (h : xs.foldrM step init = some out) :
    out = xs.foldr op init := by
  induction xs generalizing out with
  | nil => exact (Option.some.inj h).symm
  | cons a xs ih =>
    rw [List.foldrM_cons] at h
    obtain ⟨subtotal, ran, next⟩ := Option.bind_eq_some_iff.mp h
    rw [List.foldr_cons, ← ih ran]
    exact exactStep _ _ _ next

/-- Inputs to this loop have already passed the width check. When one list
ends, the untouched tail can be reused. -/
private def addCheckedLoop (bits : ℕ) :
    RationalPolynomial → RationalPolynomial → RationalPolynomial → Option RationalPolynomial
  | [], q, acc => some (acc.reverseAux q)
  | p, [], acc => some (acc.reverseAux p)
  | c :: p, d :: q, acc => do
    let coefficient ← checkCoefficient bits (c + d)
    addCheckedLoop bits p q (coefficient :: acc)

private theorem addCheckedLoop_eq {bits : ℕ} {p q acc out : RationalPolynomial}
    (h : addCheckedLoop bits p q acc = some out) : out = acc.reverseAux (add p q) := by
  induction p generalizing q acc out with
  | nil => exact (Option.some.inj h).symm
  | cons c p ih =>
    cases q with
    | nil => exact (Option.some.inj h).symm
    | cons d q =>
      simp only [addCheckedLoop] at h
      obtain ⟨coefficient, first, rest⟩ := Option.bind_eq_some_iff.mp h
      simpa only [checkCoefficient_eq first, List.reverseAux_cons, add] using ih rest

def addChecked (bits : ℕ) (p q : RationalPolynomial) : Option RationalPolynomial :=
  if p.all (coefficientFits bits) && q.all (coefficientFits bits) then
    addCheckedLoop bits p q []
  else none

theorem addChecked_eq {bits : ℕ} {p q out : RationalPolynomial}
    (h : addChecked bits p q = some out) : out = add p q := by
  unfold addChecked at h
  split at h
  · exact addCheckedLoop_eq h
  · contradiction

def subChecked (bits : ℕ) (p q : RationalPolynomial) : Option RationalPolynomial :=
  addChecked bits p (q.map Neg.neg)

theorem subChecked_eq {bits : ℕ} {p q out : RationalPolynomial}
    (h : subChecked bits p q = some out) : out = sub p q := by
  have eq := addChecked_eq (show addChecked bits p (q.map Neg.neg) = some out from h)
  simpa [sub, scale] using eq

private theorem scaleChecked_eq {bits : ℕ} {c : ℚ} {p out : RationalPolynomial}
    (h : p.mapM (fun d => checkCoefficient bits (c * d)) = some out) : out = scale c p := by
  induction p generalizing out with
  | nil => exact (Option.some.inj h).symm
  | cons d p ih =>
    rw [List.mapM_cons] at h
    obtain ⟨head, first, remaining⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, rest, eq⟩ := Option.bind_eq_some_iff.mp remaining
    rw [← Option.some.inj eq, checkCoefficient_eq first, ih rest]
    rfl

private def mulCheckedCore (bits : ℕ) (p q : RationalPolynomial) : Option RationalPolynomial :=
  p.foldrM (fun c acc => do
    let row ← q.mapM (fun d => checkCoefficient bits (c * d))
    addCheckedLoop bits row (0 :: acc) []) []

private theorem mulCheckedCore_eq {bits : ℕ} {p q out : RationalPolynomial}
    (h : mulCheckedCore bits p q = some out) : out = mul p q := by
  apply foldrM_eq_foldr_of_some (fun c acc => add (scale c q) (0 :: acc)) _ h
  intro c acc res ran
  obtain ⟨row, scaled, added⟩ := Option.bind_eq_some_iff.mp ran
  have eq : res = add row (0 :: acc) := addCheckedLoop_eq added
  simpa only [scaleChecked_eq scaled] using eq

def mulChecked (bits : ℕ) (p q : RationalPolynomial) : Option RationalPolynomial :=
  if p.all (coefficientFits bits) && q.all (coefficientFits bits) then
    mulCheckedCore bits p q
  else none

theorem mulChecked_eq {bits : ℕ} {p q out : RationalPolynomial}
    (h : mulChecked bits p q = some out) : out = mul p q := by
  unfold mulChecked at h
  split at h
  · exact mulCheckedCore_eq h
  · contradiction

private def powCheckedLoop (bits : ℕ) (p : RationalPolynomial) :
    ℕ → RationalPolynomial → Option RationalPolynomial
  | 0, acc => some acc
  | n + 1, acc =>
    match mulCheckedCore bits acc p with
    | none => none
    | some next => powCheckedLoop bits p n next

private theorem repeat_step {α : Type*} (f : α → α) (n : ℕ) (x : α) :
    Nat.repeat f n (f x) = f (Nat.repeat f n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private theorem powCheckedLoop_eq {bits n : ℕ} {p acc out : RationalPolynomial}
    (h : powCheckedLoop bits p n acc = some out) :
    out = Nat.repeat (fun a => mul a p) n acc := by
  induction n generalizing acc with
  | zero => exact (Option.some.inj h).symm
  | succ n ih =>
    simp only [powCheckedLoop] at h
    split at h
    · contradiction
    · rename_i next made
      rw [ih h, mulCheckedCore_eq made]
      exact repeat_step (fun a => mul a p) n acc

/-- Replay a power until its first over-width intermediate. The caller caps
the exponent and maximum dense length before starting this loop. -/
def powChecked (bits : ℕ) (p : RationalPolynomial) (n : ℕ) : Option RationalPolynomial :=
  if coefficientFits bits 1 && p.all (coefficientFits bits) then
    powCheckedLoop bits p n [1]
  else none

theorem powChecked_eq {bits n : ℕ} {p out : RationalPolynomial}
    (h : powChecked bits p n = some out) : out = pow p n := by
  unfold powChecked at h
  split at h
  · exact powCheckedLoop_eq h
  · contradiction

def sumChecked (bits : ℕ) (ps : List RationalPolynomial) : Option RationalPolynomial :=
  if ps.all (fun p => p.all (coefficientFits bits)) then
    ps.foldrM (fun p acc => addCheckedLoop bits p acc []) []
  else none

theorem sumChecked_eq {bits : ℕ} {ps : List RationalPolynomial} {out : RationalPolynomial}
    (h : sumChecked bits ps = some out) : out = sum ps := by
  unfold sumChecked at h
  split at h
  · refine foldrM_eq_foldr_of_some (step := fun p acc => addCheckedLoop bits p acc []) add ?_ h
    intro p acc res ran
    exact addCheckedLoop_eq ran
  · contradiction

private def evalStepChecked (bits : ℕ) (x c acc : ℚ) : Option ℚ := do
  let scaled ← checkCoefficient bits (x * acc)
  checkCoefficient bits (c + scaled)

def evalChecked (bits : ℕ) (p : RationalPolynomial) (x : ℚ) : Option ℚ :=
  if coefficientFits bits x && p.all (coefficientFits bits) then
    p.foldrM (evalStepChecked bits x) 0
  else none

theorem evalChecked_eq {bits : ℕ} {p : RationalPolynomial} {x out : ℚ}
    (h : evalChecked bits p x = some out) : out = eval p x := by
  have eval_fold (q : RationalPolynomial) :
      q.foldr (fun c acc => c + x * acc) 0 = eval q x := by
    induction q with
    | nil => rfl
    | cons c q ih => simp only [List.foldr_cons, eval, Rat.cast_id, ih]
  unfold evalChecked at h
  split at h
  · have step (c acc res : ℚ) (ran : evalStepChecked bits x c acc = some res) :
        res = c + x * acc := by
      obtain ⟨scaled, mulRan, addRan⟩ := Option.bind_eq_some_iff.mp ran
      rw [checkCoefficient_eq addRan, checkCoefficient_eq mulRan]
    exact (foldrM_eq_foldr_of_some (fun c acc => c + x * acc) step h).trans (eval_fold p)
  · contradiction

def trim : RationalPolynomial → RationalPolynomial
  | [] => []
  | c :: p =>
    match trim p with
    | [] => if c = 0 then [] else [c]
    | d :: q => c :: d :: q

private theorem trim_concat (p : RationalPolynomial) (c : ℚ) :
    trim (p ++ [c]) = if c = 0 then trim p else p ++ [c] := by
  by_cases zero : c = 0
  · subst c
    rw [if_pos rfl]
    induction p with
    | nil => simp [trim]
    | cons a p ih => simp only [List.cons_append, trim, ih]
  · rw [if_neg zero]
    induction p with
    | nil => simp [trim, zero]
    | cons a p ih =>
      rw [List.cons_append, trim, ih]
      cases p <;> rfl

private def trimTR (p : RationalPolynomial) : RationalPolynomial := p.rdropWhile (fun c => decide (c = 0))

@[csimp] private theorem trim_eq_trimTR : @trim = @trimTR := by
  funext p
  induction p using List.reverseRecOn with
  | nil => simp [trim, trimTR]
  | append_singleton p c ih =>
    simp only [trimTR, trim_concat, List.rdropWhile_concat, decide_eq_true_eq] at ih ⊢
    rw [ih]

/-- Dense addition retains the length of its longer input. -/
theorem length_add_eq_max (p q : RationalPolynomial) :
    (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons c p ih =>
    cases q with
    | nil => simp [add]
    | cons d q => simp [add, ih, Nat.succ_max_succ]

theorem length_sub_eq_max (p q : RationalPolynomial) :
    (sub p q).length = max p.length q.length := by
  rw [sub, length_add_eq_max, scale, List.length_map]

theorem length_mul_le (p q : RationalPolynomial) :
    (mul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [mul]
  | cons c p ih =>
    change (add (scale c q) (0 :: mul p q)).length ≤ (c :: p).length + q.length
    simp only [length_add_eq_max, scale, List.length_map, List.length_cons]
    exact max_le (by omega) (by omega)

theorem length_pow_le (p : RationalPolynomial) (n : ℕ) :
    (pow p n).length ≤ 1 + n * p.length := by
  induction n with
  | zero => simp [pow, Nat.repeat]
  | succ n ih =>
    change (mul (pow p n) p).length ≤ 1 + (n + 1) * p.length
    calc
      _ ≤ (pow p n).length + p.length := length_mul_le _ _
      _ ≤ (1 + n * p.length) + p.length := Nat.add_le_add_right ih _
      _ = _ := by rw [Nat.succ_mul, Nat.add_assoc]

open scoped BigOperators in
/-- The work budget covers the sum of the convolution bounds at all power prefixes. -/
theorem powerConvolutionWork_covers_prefixes (p : RationalPolynomial) (degree : ℕ) :
    (∑ k ∈ Finset.range degree, convolutionWork (pow p k).length p.length) ≤
      powerConvolutionWork p.length degree := by
  calc
    _ ≤ ∑ _k ∈ Finset.range degree, convolutionWork (1 + degree * p.length) p.length := by
      apply Finset.sum_le_sum
      intro k hk
      unfold convolutionWork
      apply Nat.mul_le_mul_right
      exact (length_pow_le p k).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.mem_range.mp hk).le) _)
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range, powerConvolutionWork]

theorem length_sum_le (ps : List RationalPolynomial) (cap : ℕ)
    (h : ∀ p ∈ ps, p.length ≤ cap) : (sum ps).length ≤ cap := by
  induction ps with
  | nil => simp [sum]
  | cons p ps ih =>
    change (add p (sum ps)).length ≤ cap
    rw [length_add_eq_max]
    exact max_le (h p (List.mem_cons_self ..)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

variable {F : Type*} [Field F] [CharZero F]

theorem eval_add (p q : RationalPolynomial) (x : F) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons c p ih =>
    cases q with
    | nil => simp [add, eval]
    | cons d q =>
      simp only [add, eval, Rat.cast_add, ih]
      ring

theorem eval_scale (c : ℚ) (p : RationalPolynomial) (x : F) :
    eval (scale c p) x = (c : F) * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons d p ih =>
    change ((c * d : ℚ) : F) + x * eval (scale c p) x =
      (c : F) * ((d : F) + x * eval p x)
    rw [Rat.cast_mul, ih]
    ring

theorem eval_sub (p q : RationalPolynomial) (x : F) : eval (sub p q) x = eval p x - eval q x := by
  simp [sub, eval_add, eval_scale, sub_eq_add_neg]

theorem eval_mul (p q : RationalPolynomial) (x : F) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval]
  | cons c p ih =>
    change eval (add (scale c q) (0 :: mul p q)) x = _
    simp only [eval_add, eval_scale, eval, Rat.cast_zero, zero_add, ih]
    ring

theorem eval_pow (p : RationalPolynomial) (n : ℕ) (x : F) : eval (pow p n) x = eval p x ^ n := by
  induction n with
  | zero => simp [pow, Nat.repeat, eval]
  | succ n ih =>
    change eval (mul (pow p n) p) x = _
    rw [eval_mul, ih, pow_succ]

theorem eval_sum (ps : List RationalPolynomial) (x : F) :
    eval (sum ps) x = (ps.map (fun p => eval p x)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [sum, List.foldr_cons, List.map_cons, List.sum_cons, eval_add]
    rw [← sum, ih]

omit [CharZero F] in
theorem eval_trim (p : RationalPolynomial) (x : F) : eval (trim p) x = eval p x := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [trim]
    split
    · rename_i h
      have hz : eval p x = 0 := by simpa [h, eval] using ih.symm
      by_cases hc : c = 0 <;> simp [hc, eval, hz]
    · rename_i h
      rw [h] at ih
      simp only [eval] at ih ⊢
      rw [ih]

end RationalPolynomial

end Max
