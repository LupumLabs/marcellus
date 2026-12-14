import Navier.ReachedBlockOrbit.Phase
import Lean.Elab.Command

/-!
# Exact reached words and a same-orientation tangent

The rounded unknown is the rational vector `Y = (Z-x)/(hδ)`. Each window
subtracts its own nearest-even words and then changes mesh. The executable
integer recurrence below refines this rational recurrence for every positive
width and every window. The finite certificates verify complete prefixes
starting with the zero vector.
-/

namespace Navier.ReachedBlockOrbit.ReachedWords

open scoped BigOperators

/-- The interior map sees the old left, center and right values together. -/
private def interiorAux {α β : Type} (pin : α → β) (f : ℕ → α → α → α → β) :
    ℕ → α → List α → List β
  | _, _, [] => []
  | _, _, [c] => [pin c]
  | i, l, c :: r :: rest => f i l c r :: interiorAux pin f (i+1) c (r :: rest)

/-- Apply the endpoint row on both ends and the three-point row on the interior. -/
def stencil {α β : Type} (pin : α → β) (f : ℕ → α → α → α → β) : List α → List β
  | [] => []
  | l :: rest => pin l :: interiorAux pin f 1 l rest

private theorem interiorAux_length {α β : Type} (pin : α → β)
    (f : ℕ → α → α → α → β) (xs : List α) (start : ℕ) (left : α) :
    (interiorAux pin f start left xs).length = xs.length := by
  induction xs generalizing start left with
  | nil => rfl
  | cons center tail ih =>
    cases tail with
    | nil => rfl
    | cons right rest =>
      change (f start left center right :: interiorAux pin f (start + 1) center
        (right :: rest)).length = (center :: right :: rest).length
      exact congrArg Nat.succ (ih (start + 1) center)

theorem stencil_length {α β : Type} (pin : α → β) (f : ℕ → α → α → α → β)
    (xs : List α) : (stencil pin f xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons left rest => exact congrArg Nat.succ (interiorAux_length pin f rest 1 left)

private theorem interiorAux_getD {α β : Type} (pin : α → β)
    (f : ℕ → α → α → α → β) (d : α) (e : β) (xs : List α)
    (start : ℕ) (left : α) (k : ℕ) (hk : k < xs.length) :
    (interiorAux pin f start left xs).getD k e =
      if k + 1 = xs.length then pin (xs.getD k d) else
        f (start + k) ((left :: xs).getD k d) (xs.getD k d) (xs.getD (k + 1) d) := by
  induction xs generalizing start left k with
  | nil => simp at hk
  | cons center tail ih =>
    cases tail with
    | nil =>
      have hZero : k = 0 := by simp at hk; omega
      subst k
      rfl
    | cons right rest =>
      cases k with
      | zero =>
        change (f start left center right :: _).getD 0 e = _
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons,
          Nat.zero_add, Nat.add_zero, Nat.succ.injEq, Nat.zero_ne_add_one, if_false]
      | succ k =>
        change (f start left center right :: interiorAux pin f (start + 1) center
          (right :: rest)).getD (k + 1) e = _
        have hk' : k < (right :: rest).length := Nat.lt_of_succ_lt_succ hk
        rw [List.getD_cons_succ, ih (start + 1) center k hk']
        simp only [List.length_cons, Nat.succ.injEq, List.getD_cons_succ]
        rw [show start + 1 + k = start + (k + 1) by omega]

/-- Every admissible face uses its pin or the three consecutive input values.
In the interior, the face bound and the endpoint test bound both neighbors. -/
theorem stencil_getD {α β : Type} (pin : α → β) (f : ℕ → α → α → α → β)
    (xs : List α) (d : α) (e : β) (i : ℕ) (hi : i < xs.length) :
    (stencil pin f xs).getD i e =
      if i = 0 ∨ i + 1 = xs.length then pin (xs.getD i d) else
        f i (xs.getD (i - 1) d) (xs.getD i d) (xs.getD (i + 1) d) := by
  cases xs with
  | nil => simp at hi
  | cons left rest =>
    cases i with
    | zero =>
      change (pin left :: _).getD 0 e = _
      simp only [List.getD_cons_zero, true_or, if_true]
    | succ k =>
      change (pin left :: interiorAux pin f 1 left rest).getD (k + 1) e = _
      rw [List.getD_cons_succ, interiorAux_getD pin f d e rest 1 left k
        (Nat.lt_of_succ_lt_succ hi)]
      simp only [Nat.succ_ne_zero, List.length_cons, Nat.succ.injEq, false_or,
        List.getD_cons_succ, Nat.add_sub_cancel]
      rw [Nat.add_comm 1 k]

private theorem stencil_map {α β γ δ : Type}
    (a : α → β) (b : γ → δ) (p : α → γ) (p' : β → δ)
    (f : ℕ → α → α → α → γ) (f' : ℕ → β → β → β → δ)
    (pin : ∀ x, b (p x) = p' (a x))
    (row : ∀ i l c r, b (f i l c r) = f' i (a l) (a c) (a r)) (ys : List α) :
    (stencil p f ys).map b = stencil p' f' (ys.map a) := by
  have aux (xs : List α) : ∀ i l, (interiorAux p f i l xs).map b =
      interiorAux p' f' i (a l) (xs.map a) := by
    induction xs with
    | nil => simp [interiorAux]
    | cons c rest ih =>
      intro i l
      cases rest with
      | nil => simp [interiorAux, pin]
      | cons r tail =>
        simpa only [interiorAux, List.map_cons, row, List.cons.injEq, true_and] using
          ih (i+1) c
  cases ys <;> simp [stencil, pin, aux]

/-- Apply `FlatDyadicPhase.roundEven` to the canonical rational numerator and denominator. -/
def word (x : ℚ) : ℤ := FlatDyadicPhase.roundEven x.num x.den

def residual (x : ℚ) : ℚ := (word x : ℚ) - x

/-- This witness has definitionally the value used by the executable replay. -/
def wordReceipt (x : ℚ) : Phase.Word x where
  value := word x
  close := by
    simpa only [word, Rat.num_div_den] using (FlatDyadicPhase.roundEven_cell x.num x.den_pos).1
  even_at_tie := by
    intro tie
    apply Int.even_iff.mpr
    apply (FlatDyadicPhase.roundEven_cell x.num x.den_pos).2
    simpa only [word, Rat.num_div_den] using tie

private theorem round_div (a : ℤ) {d : ℕ} (hd : 0 < d) :
    FlatDyadicPhase.roundEven a d = word ((a : ℚ)/d) :=
  (Phase.Word.ofFraction a d hd).value_unique (wordReceipt _)

theorem residual_bound (x : ℚ) : |residual x| ≤ 1/2 := (wordReceipt x).close

/-- Uniform interiors have coordinate `i/N`. Shifted interiors have
coordinate `(3i+1)/(3N)`. Endpoint rows are handled by `stencil`. -/
def coordinateNum (s : Bool) (i : ℕ) := if s then 3*i+1 else i
def coordinateDen (s : Bool) (N : ℕ) := if s then 3*N else N

def shape (N : ℕ) (s : Bool) (i : ℕ) : ℚ :=
  let x : ℚ := (coordinateNum s i : ℚ) / coordinateDen s N
  x*(1-x)/2

/-- Four times the reciprocal normalized width of cell `i` (right node).
With an interior node, the shifted boundary widths are `4/3` and `2/3`.
The sole cell at width one has the same endpoints on both meshes. -/
def slopeMultiplier (N : ℕ) (s : Bool) (i : ℕ) : ℤ :=
  if s ∧ 1 < N then if i = 1 then 3 else if i = N then 6 else 4 else 4

def slope (N : ℕ) (s : Bool) (i : ℕ) (l c : ℚ) : ℚ :=
  (slopeMultiplier N s i : ℚ) * (c-l)/4

/-- Face polynomial at coupling `1/20` and quantum `1/(4N)`.
Its arguments are the two normalized cell slopes. -/
def fluxOperand (N : ℕ) (q l r : ℚ) : ℚ :=
  4*N*q - (r-l)/80 + q*(l^2+r^2)/(160*N)

theorem fluxOperand_from_physical {N : ℕ} (hN : 0 < N) (q l r : ℚ) :
    let δ : ℚ := 1/(4*N)
    let L := 1 + δ*l
    let R := 1 + δ*r
    (q*(1 + ((L-1)^2+(R-1)^2)/40) - (R-L)/80)/δ = fluxOperand N q l r := by
  dsimp [fluxOperand]
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

def interiorOperand (N : ℕ) (s : Bool) (i : ℕ) (l c r : ℚ) : ℚ :=
  fluxOperand N (shape N s i) (slope N s i l c) (slope N s (i+1) c r)

/-- The reverse remap has its exceptional `(l+3c)/4` row at face one. -/
def interiorRemap (s : Bool) (i : ℕ) (l c r : ℚ) : ℚ :=
  if s then if i = 1 then (l+3*c)/4 else (l+2*c)/3 else (2*c+r)/3

def step (N : ℕ) (s : Bool) (y : List ℚ) : List ℚ :=
  let incoming := stencil id (fun i l c r => c - (word (interiorOperand N s i l c r) : ℚ)) y
  stencil id (interiorRemap s) incoming

/-- Outgoing window starts. The flat primitive gives the initial zero vector. -/
def reached (N : ℕ) : ℕ → List ℚ
  | 0 => List.replicate (N+1) 0
  | j+1 => step N (j%2=1) (reached N j)

def operand (N j i : ℕ) : ℚ :=
  let y := reached N j
  if i = 0 ∨ N ≤ i then 0 else
    interiorOperand N (j%2=1) i (y.getD (i-1) 0) (y.getD i 0) (y.getD (i+1) 0)

def secondDifference (N j i : ℕ) : ℚ :=
  operand N j (i-1) - 2*operand N j i + operand N j (i+1)

namespace Carrier

/-- Every coordinate has a shared positive denominator. The reverse remap
uses the common multiple 12 for the exceptional and ordinary rows. -/
def scale (s : Bool) : ℕ := if s then 12 else 3

def denominator : ℕ → ℕ
  | 0 => 1
  | j+1 => scale (j%2=1) * denominator j

theorem denominator_pos (j : ℕ) : 0 < denominator j := by
  induction j with
  | zero => decide
  | succ j ih =>
    apply Nat.mul_pos _ ih
    unfold scale
    split <;> decide

def decode (d : ℕ) (z : ℤ) : ℚ := (z : ℚ)/d

/-- Integer numerator and denominator of the actual nonlinear operand.
Both cell slopes use denominator `4*d`. Neither the operand nor the
remapped state is rounded while forming this pair. -/
def fraction (N : ℕ) (s : Bool) (d i : ℕ) (l c r : ℤ) : ℤ × ℕ :=
  let a := coordinateNum s i
  let b := coordinateDen s N
  let h : ℤ := (a : ℤ)*((b : ℤ)-a)
  let t := 2*b*b
  let v := 4*d
  let uL := slopeMultiplier N s i * (c-l)
  let uR := slopeMultiplier N s (i+1) * (r-c)
  (h * (640*N*N*v*v + uL*uL + uR*uR) - (2*N*v*t : ℕ)*(uR-uL), t*(160*N)*v*v)

private theorem coordinateDen_pos {N : ℕ} (hN : 0 < N) (s : Bool) :
    0 < coordinateDen s N := by cases s <;> simp [coordinateDen] <;> omega

theorem fraction_pos {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (s : Bool)
    (i : ℕ) (l c r : ℤ) : 0 < (fraction N s d i l c r).2 := by
  have := coordinateDen_pos hN s
  dsimp [fraction]
  positivity

theorem fraction_value {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (s : Bool)
    (i : ℕ) (l c r : ℤ) :
    decode (fraction N s d i l c r).2 (fraction N s d i l c r).1 =
      interiorOperand N s i (decode d l) (decode d c) (decode d r) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hb : (coordinateDen s N : ℚ) ≠ 0 := by exact_mod_cast (coordinateDen_pos hN s).ne'
  dsimp [fraction, decode, interiorOperand, fluxOperand, slope, shape]
  push_cast
  field_simp
  ring

def evolve (N : ℕ) (s : Bool) (d i : ℕ) (l c r : ℤ) : ℤ :=
  let (num, den) := fraction N s d i l c r
  c - d * FlatDyadicPhase.roundEven num den

def remap (s : Bool) (i : ℕ) (l c r : ℤ) : ℤ :=
  if s then if i = 1 then 3*(l+3*c) else 4*(l+2*c) else 2*c+r

def advance (N : ℕ) (s : Bool) (d : ℕ) (v : List ℤ) : List ℤ :=
  stencil (fun c : ℤ => (scale s : ℤ)*c) (remap s) (stencil id (evolve N s d) v)

def rows (N : ℕ) : ℕ → List ℤ
  | 0 => List.replicate (N+1) 0
  | j+1 => advance N (j%2=1) (denominator j) (rows N j)

private theorem decode_evolve {N d : ℕ} (hN : 0 < N) (hd : 0 < d) (s : Bool)
    (i : ℕ) (l c r : ℤ) :
    decode d (evolve N s d i l c r) =
      decode d c - word (interiorOperand N s i (decode d l) (decode d c) (decode d r)) := by
  have guard := round_div (fraction N s d i l c r).1 (fraction_pos hN hd s i l c r)
  change FlatDyadicPhase.roundEven _ _ = word (decode _ _) at guard
  rw [fraction_value hN hd] at guard
  unfold evolve
  simp only [guard, decode, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

private theorem decode_remap {d : ℕ} (hd : 0 < d) (s : Bool) (i : ℕ) (l c r : ℤ) :
    decode (scale s*d) (remap s i l c r) =
      interiorRemap s i (decode d l) (decode d c) (decode d r) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  cases s <;> simp only [scale, remap, interiorRemap, Bool.false_eq_true, if_false, if_true]
  all_goals (try split_ifs) <;> unfold decode <;> push_cast <;> field_simp <;> ring

/-- The exact integer state decodes to the autonomous rational orbit at all
windows and all positive widths, independently of any finite certificate. -/
theorem decode_rows {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (rows N j).map (decode (denominator j)) = reached N j := by
  induction j with
  | zero => simp [rows, reached, denominator, decode]
  | succ j ih =>
    let s : Bool := j%2=1
    let d := denominator j
    have hd : 0 < d := denominator_pos j
    have pin (c : ℤ) : decode (scale s*d) ((scale s : ℤ)*c) = decode d c := by
      cases s <;> simp [decode, scale, mul_div_mul_left]
    change (advance N s d (rows N j)).map (decode (scale s*d)) = step N s (reached N j)
    unfold advance step
    rw [stencil_map (decode d) (decode (scale s*d)) _ id _ (interiorRemap s) pin
      (decode_remap hd s)]
    change (rows N j).map (decode d) = reached N j at ih
    rw [stencil_map (decode d) (decode d) id id (evolve N s d)
      (fun i l c r => c - (word (interiorOperand N s i l c r) : ℚ))
      (fun _ => rfl) (decode_evolve hN hd s), ih]

end Carrier

/-- The tangent at the preceding same-orientation slopes is affine in the
current slopes. Its predictor slopes may vary at every face and window. -/
def tangent (N : ℕ) (q L R l r : ℚ) : ℚ :=
  fluxOperand N q L R - ((r-R)-(l-L))/80 +
    q*(2*L*(l-L) + 2*R*(r-R))/(160*N)

def excess (N : ℕ) (q L R l r : ℚ) : ℚ :=
  q*((l-L)^2+(r-R)^2)/(160*N)

theorem tangent_expansion (N : ℕ) (q L R l r : ℚ) :
    fluxOperand N q l r = tangent N q L R l r + excess N q L R l r := by
  simp only [tangent, excess, fluxOperand]
  ring

theorem excess_nonneg (N : ℕ) {q : ℚ} (hq : 0 ≤ q) (L R l r : ℚ) :
    0 ≤ excess N q L R l r := by unfold excess; positivity

theorem word_monotone : Monotone word :=
  fun x y h => (wordReceipt x).value_mono (wordReceipt y) h

/-- Distance to the upper boundary of the current word's cell. At an exact
half tie the parity of the actual word determines which boundary it is. -/
def upperGap (x : ℚ) : ℚ := (word x : ℚ) + 1/2 - x

theorem stable_below_upper_gap {x c : ℚ} (hc : 0 ≤ c) (safe : c < upperGap x) :
    word (x+c) = word x := by
  have mono := word_monotone (show x ≤ x+c by linarith)
  have bound := (abs_le.mp (residual_bound (x+c))).2
  unfold upperGap at safe
  unfold residual at bound
  have u : (word (x+c) : ℚ) < (word x : ℚ)+1 := by linarith
  have : word (x+c) < word x+1 := by exact_mod_cast u
  omega

private theorem residual_difference_le_one (x y : ℚ) : |residual x-residual y| ≤ 1 := by
  have hx := residual_bound x
  have hy := residual_bound y
  linarith [abs_sub (residual x) (residual y)]

/-- A small one-sided layer and the mean linearization excess pay for every
change of word. The second term permits larger defects without a word cap. -/
theorem one_sided_residual_bound {η c : ℚ} (hη : 0 < η) (hc : 0 ≤ c) (x : ℚ) :
    |residual (x+c) - residual x| ≤ (1+1/η)*c + (if upperGap x ≤ η then 1 else 0) := by
  have nonneg : 0 ≤ (1+1/η)*c := by positivity
  by_cases layer : upperGap x ≤ η
  · simpa only [if_pos layer] using (residual_difference_le_one (x+c) x).trans (by linarith)
  rw [if_neg layer, add_zero]
  by_cases tiny : c ≤ η
  · have same := stable_below_upper_gap hc (lt_of_le_of_lt tiny (lt_of_not_ge layer))
    simp only [residual, same, show (word x : ℚ)-(x+c)-((word x : ℚ)-x) = -c by ring,
      abs_neg, abs_of_nonneg hc]
    nlinarith [mul_nonneg hc (show 0 ≤ 1/η by positivity)]
  · have one : 1 ≤ c/η := (one_le_div hη).mpr (le_of_lt (lt_of_not_ge tiny))
    apply (residual_difference_le_one (x+c) x).trans
    simpa only [add_mul, one_mul, one_div, ← div_eq_inv_mul] using
      (show 1 ≤ c + c/η by linarith)

/-- Weighted comparison for a block or elapsed query. The hypothesis
`actual = predicted + cost` is supplied by `tangent_expansion` for this
orbit. The right side needs only upper-boundary occupation and a weighted
mean squared same-orientation slope change. The signed tangent charge
remains an independent analytic obligation. -/
theorem weighted_tangent_bound {ι : Type*} (S : Finset ι) (w actual predicted cost : ι → ℚ)
    {η : ℚ} (hη : 0 < η) (nonneg : ∀ i ∈ S, 0 ≤ cost i)
    (expand : ∀ i ∈ S, actual i = predicted i + cost i) :
    |∑ i ∈ S, w i * (residual (actual i) - residual (predicted i))| ≤
      (1+1/η)*(∑ i ∈ S, |w i| * cost i) +
        ∑ i ∈ S, if upperGap (predicted i) ≤ η then |w i| else 0 := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, expand i hi]
  have e := mul_le_mul_of_nonneg_left
    (one_sided_residual_bound hη (nonneg i hi) (predicted i)) (abs_nonneg (w i))
  split_ifs at e ⊢ <;> linarith only [e]

private def reachedSlope (N j i : ℕ) : ℚ :=
  let y := reached N j
  slope N (j%2=1) i (y.getD (i-1) 0) (y.getD i 0)

/-- Linearize at the slopes of window `earlier` and evaluate at window
`earlier + 2` on the same mesh. Startup windows have no such predictor. -/
def laggedTangent (N earlier i : ℕ) : ℚ :=
  if i = 0 ∨ N ≤ i then 0 else
    tangent N (shape N ((earlier+2)%2=1) i)
      (reachedSlope N earlier i) (reachedSlope N earlier (i+1))
      (reachedSlope N (earlier+2) i) (reachedSlope N (earlier+2) (i+1))

def laggedExcess (N earlier i : ℕ) : ℚ :=
  if i = 0 ∨ N ≤ i then 0 else
    excess N (shape N ((earlier+2)%2=1) i)
      (reachedSlope N earlier i) (reachedSlope N earlier (i+1))
      (reachedSlope N (earlier+2) i) (reachedSlope N (earlier+2) (i+1))

theorem lagged_expansion (N earlier i : ℕ) :
    operand N (earlier+2) i = laggedTangent N earlier i + laggedExcess N earlier i := by
  by_cases pin : i = 0 ∨ N ≤ i
  · simp [pin, operand, laggedTangent, laggedExcess]
  · simpa only [operand, laggedTangent, laggedExcess, if_neg pin,
      reachedSlope, interiorOperand, Nat.add_sub_cancel] using
      tangent_expansion N (shape N ((earlier+2)%2=1) i)
        (reachedSlope N earlier i) (reachedSlope N earlier (i+1))
        (reachedSlope N (earlier+2) i) (reachedSlope N (earlier+2) (i+1))

theorem laggedExcess_nonneg (N earlier i : ℕ) : 0 ≤ laggedExcess N earlier i := by
  unfold laggedExcess
  split_ifs with pin
  · rfl
  apply excess_nonneg
  have inside : i < N := by omega
  let s : Bool := (earlier+2)%2=1
  have hb : 0 < coordinateDen s N := by cases s <;> simp [coordinateDen] <;> omega
  have hab : coordinateNum s i ≤ coordinateDen s N := by
    cases s <;> simp [coordinateNum, coordinateDen] <;> omega
  have upper : (coordinateNum s i : ℚ) / coordinateDen s N ≤ 1 :=
    (div_le_one (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr upper)) (by norm_num)


/-- Every rational replay has exactly zero scaled increments
at the two pinned endpoints and one nodal coordinate per face. -/
theorem reached_geometry (N j : ℕ) :
    (reached N j).length = N+1 ∧ (reached N j).head? = some 0 ∧
      (reached N j).getLast? = some 0 := by
  have shape_of_stencil (f : ℕ → ℚ → ℚ → ℚ → ℚ) (xs : List ℚ) :
      (stencil id f xs).length = xs.length ∧ (stencil id f xs).head? = xs.head? ∧
        (stencil id f xs).getLast? = xs.getLast? := by
    have aux (ys : List ℚ) : ∀ i l, (interiorAux id f i l ys).length = ys.length ∧
        (interiorAux id f i l ys).getLast? = ys.getLast? := by
      induction ys with
      | nil => intro i l; exact ⟨rfl, rfl⟩
      | cons c tail ih =>
        intro i l
        cases tail with
        | nil => exact ⟨rfl, rfl⟩
        | cons r rs =>
          obtain ⟨len, last⟩ := ih (i+1) c
          have ne : interiorAux id f (i+1) c (r::rs) ≠ [] := by intro h; simp [h] at len
          exact ⟨congrArg Nat.succ len, by
            rw [interiorAux, List.getLast?_cons_of_ne_nil ne, List.getLast?_cons_cons, last]⟩
    cases xs with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons l tail =>
      cases tail with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons c rest =>
        obtain ⟨len, last⟩ := aux (c::rest) 1 l
        have ne : interiorAux id f 1 l (c::rest) ≠ [] := by intro h; simp [h] at len
        exact ⟨congrArg Nat.succ len, rfl, by
          rw [stencil, List.getLast?_cons_of_ne_nil ne, List.getLast?_cons_cons, last]⟩
  induction j with
  | zero => simp [reached, List.head?_replicate, List.getLast?_replicate]
  | succ j ih =>
    let s : Bool := j%2=1
    let f := fun i l c r => c - (word (interiorOperand N s i l c r) : ℚ)
    have evol := shape_of_stencil f (reached N j)
    have moved := shape_of_stencil (interiorRemap s) (stencil id f (reached N j))
    exact ⟨moved.1.trans (evol.1.trans ih.1),
      moved.2.1.trans (evol.2.1.trans ih.2.1), moved.2.2.trans (evol.2.2.trans ih.2.2)⟩

theorem reached_weighted_tangent_bound {ι : Type*} (S : Finset ι) (N : ℕ)
    (earlier i : ι → ℕ) (w : ι → ℚ) {η : ℚ} (hη : 0 < η) :
    |∑ k ∈ S, w k * (residual (operand N (earlier k+2) (i k)) -
        residual (laggedTangent N (earlier k) (i k)))| ≤
      (1+1/η)*(∑ k ∈ S, |w k| * laggedExcess N (earlier k) (i k)) +
        ∑ k ∈ S, if upperGap (laggedTangent N (earlier k) (i k)) ≤ η then |w k| else 0 :=
  weighted_tangent_bound S w _ _ _ hη (fun k _ => laggedExcess_nonneg N (earlier k) (i k))
    (fun k _ => lagged_expansion N (earlier k) (i k))

section Certificates

open Lean Elab Command

/-- A snapshot is merely a proposed list of integers. Its contents become
ordinary Lean literals. The following command proves equality to the
previous exact step in the kernel, starting with the flat initial state. -/
local elab "reachedCarrierSnapshot% " n:num j:num : term =>
  return toExpr (Carrier.rows n.getNat j.getNat)

local elab "reachedCertifyPrefix " width:num depth:num : command => do
  let name (stem : String) (j : Nat) := mkIdent (Name.mkSimple s!"{stem}_{width.getNat}_{j}")
  let first := name "carrier" 0
  let firstEq := name "reachedCarrier" 0
  elabCommand (← `(private def $first := Carrier.rows $width 0))
  elabCommand (← `(private theorem $firstEq : Carrier.rows $width 0 = $first := rfl))
  for j in [:depth.getNat] do
    let sample := name "carrier" (j+1)
    let cert := name "reachedCarrier" (j+1)
    let last := name "reachedCarrier" j
    let idx := Syntax.mkNumLit (toString (j+1))
    elabCommand (← `(private def $sample : List ℤ := reachedCarrierSnapshot% $width $idx))
    elabCommand (← `(private theorem $cert : Carrier.rows $width $idx = $sample := by
      rw [Carrier.rows, $last:term]
      decide +kernel))

set_option maxRecDepth 6000 in
reachedCertifyPrefix 64 8

set_option maxRecDepth 6000 in
reachedCertifyPrefix 256 64

/-- The actual nodal values and the operand at the uniform start `8/64`. -/
theorem reached64_face4 :
    (reached 64 8).getD 3 0 = -589897/13122 ∧
    (reached 64 8).getD 4 0 = -43124/729 ∧
    (reached 64 8).getD 5 0 = -1976/27 ∧
    operand 64 8 4 = 2256591474930821/300918390128640 := by
  unfold operand
  rw [← Carrier.decode_rows (N := 64) (by decide) 8, reachedCarrier_64_8]
  decide +kernel

/-- An upward tie of the frozen flat template becomes a strict lower-side
word. The signed change in word is `−1`, although the displacement in
period-two phase is smaller than one thousandth of a turn. -/
theorem frozen_tie_crosses :
    let actual := operand 64 8 4
    let flat := operand 64 0 4
    flat = 15/2 ∧ word flat = 8 ∧ 13/2 < actual ∧ actual < 15/2 ∧ word actual = 7 ∧
      residual actual = -150162744030341/300918390128640 ∧ residual flat = 1/2 ∧
      (actual-flat)/2 = -296451033979/601836780257280 ∧ |(actual-flat)/2| < 1/1000 ∧
      word actual - word flat = -1 := by
  dsimp only
  rw [reached64_face4.2.2.2]
  decide +kernel

/-- Opposite signs on the same reached uniform input at `64/256 = 1/4`.
The sign margins are those of the reported faces, expressed as rationals. -/
theorem mixed_curvature :
    secondDifference 256 64 109 < -(6741110/100000000) ∧
      3901257/100000000 < secondDifference 256 64 135 := by
  unfold secondDifference operand
  rw [← Carrier.decode_rows (N := 256) (by decide) 64, reachedCarrier_256_64]
  decide +kernel

theorem neither_curvature_sign :
    ¬(∀ i, 2 ≤ i → i+1 < 256 → secondDifference 256 64 i ≤ 0) ∧
      ¬(∀ i, 2 ≤ i → i+1 < 256 → 0 ≤ secondDifference 256 64 i) := by
  constructor
  · intro concave
    linarith [concave 135 (by decide) (by decide), mixed_curvature.2]
  · intro convex
    linarith [convex 109 (by decide) (by decide), mixed_curvature.1]

/-- Window three is the first shifted window with a reached shifted predictor. -/
theorem first_shifted_lagged_comparison :
    laggedTangent 4 1 1 = 120499/69120 ∧
    laggedExcess 4 1 1 = 641/839808 ∧ operand 4 3 1 = 29294077/16796160 := by
  decide +kernel

/-- The lagged tangent selects the reached word on the frozen-template
counterexample. It too can cross a threshold, already at face 24 of the
width-256 window of index ten. The correction has the proved upward direction. -/
theorem lagged_tangent_controls :
    word (laggedTangent 64 6 4) = 7 ∧
    word (laggedTangent 256 8 24) = 43 ∧ word (operand 256 10 24) = 44 ∧
    0 < laggedExcess 256 8 24 ∧ laggedExcess 256 8 24 < 1/10000 := by
  unfold laggedTangent laggedExcess reachedSlope operand
  simp only [Nat.reduceAdd]
  rw [← Carrier.decode_rows (N := 64) (by decide) 8, reachedCarrier_64_8,
    ← Carrier.decode_rows (N := 64) (by decide) 6, reachedCarrier_64_6,
    ← Carrier.decode_rows (N := 256) (by decide) 10, reachedCarrier_256_10,
    ← Carrier.decode_rows (N := 256) (by decide) 8, reachedCarrier_256_8]
  decide +kernel

end Certificates

end Navier.ReachedBlockOrbit.ReachedWords
