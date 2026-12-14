import Navier.ReachedBlockOrbit.Blocks
import Navier.ReachedBlockOrbit.ReachedAccess

/-!
# Both histories and their reached secant

The columns store the normalized nodal increments `Y=(Z−x)/(hδ)`, with
`h=1/N` and `δ=h/4`. An elapsed stop freezes each history's own incoming
operand. The response `h(Yᴵ−Yᴮ)` has exactly the source convention of
`Blocks.Evolution`. Endpoint rows are identities in both transports.
-/

namespace Navier.ReachedBlockOrbit.Orbit

open scoped BigOperators Matrix
noncomputable section

abbrev Node (N : ℕ) := Fin (N+1)
def spacing (N : ℕ) : ℝ := 1/(N : ℝ)

theorem spacing_pos {N : ℕ} (width : 0 < N) : 0 < spacing N := by
  unfold spacing
  positivity

theorem spacing_mul_width {N : ℕ} (width : 0 < N) : spacing N * (N : ℝ) = 1 := by
  simp [spacing, show (N : ℝ) ≠ 0 by exact_mod_cast width.ne']

structure State (N : ℕ) where
  rounded : Node N → ℝ
  ideal : Node N → ℝ

def State.response {N : ℕ} (z : State N) : Node N → ℝ :=
  spacing N • (z.ideal - z.rounded)

def left {N : ℕ} (i : Node N) : Node N := ⟨i.val-1, by have := i.isLt; omega⟩
def right {N : ℕ} (i : Node N) : Node N := ⟨min (i.val+1) N, by omega⟩

def Boundary {N : ℕ} (i : Node N) : Prop := i.val = 0 ∨ i.val = N
instance {N : ℕ} (i : Node N) : Decidable (Boundary i) := inferInstanceAs (Decidable (_ ∨ _))

private theorem right_val {N : ℕ} {i : Node N} (inside : ¬ Boundary i) :
    (right i).val = i.val+1 := by
  have hi := i.isLt
  unfold Boundary at inside
  exact Nat.min_eq_left (by omega)

private def row {N : ℕ} (a b : Node N → ℝ) : Matrix (Node N) (Node N) ℝ := fun i k =>
  (if k = left i then a i else 0) + (if k = i then 1-a i-b i else 0) +
    (if k = right i then b i else 0)

private theorem row_action {N : ℕ} (a b x : Node N → ℝ) (i : Node N) :
    (row a b *ᵥ x) i = a i*x (left i) + (1-a i-b i)*x i + b i*x (right i) := by
  simp [row, Matrix.mulVec, dotProduct, add_mul, ite_mul, Finset.sum_add_distrib]

private def transportRow {N : ℕ} (a b : Node N → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (hs : ∀ i, a i + b i ≤ 1) : Blocks.Transport (Node N) :=
  ⟨row a b, Matrix.mem_rowStochastic_iff_sum.mpr ⟨by
    intro i k
    have center : 0 ≤ 1-a i-b i := by linarith [hs i]
    dsimp [row]
    apply add_nonneg (add_nonneg (ite_nonneg (ha i) le_rfl) (ite_nonneg center le_rfl))
    exact ite_nonneg (hb i) le_rfl, by
    intro i
    simp [row, Finset.sum_add_distrib]
    ring⟩⟩

private def remapLeft {N : ℕ} (s : Bool) (i : Node N) : ℝ :=
  if Boundary i then 0 else if s then if i.val = 1 then 1/4 else 1/3 else 0

private def remapRight {N : ℕ} (s : Bool) (i : Node N) : ℝ :=
  if Boundary i then 0 else if s then 0 else 1/3

/-- The forward row is `(2c+r)/3`. The reverse row is `(l+3c)/4` at
the first interior node and `(l+2c)/3` elsewhere. -/
def remap (N : ℕ) (shifted : Bool) : Blocks.Transport (Node N) :=
  transportRow (remapLeft shifted) (remapRight shifted)
    (by intro i; unfold remapLeft; split_ifs <;> norm_num)
    (by intro i; unfold remapRight; split_ifs <;> norm_num)
    (by intro i; unfold remapLeft remapRight; split_ifs <;> norm_num)

theorem remap_action (N : ℕ) (s : Bool) (x : Node N → ℝ) (i : Node N) :
    ((remap N s).val *ᵥ x) i =
      if Boundary i then x i else
      if s then if i.val = 1 then (x (left i)+3*x i)/4 else (x (left i)+2*x i)/3
      else (2*x i+x (right i))/3 := by
  change (row (remapLeft s) (remapRight s) *ᵥ x) i = _
  rw [row_action]
  unfold remapLeft remapRight
  split_ifs <;> ring

def inverseWidth (N : ℕ) (s : Bool) (cell : ℕ) : ℝ :=
  (ReachedWords.slopeMultiplier N s cell : ℝ)/4

def leftSlope {N : ℕ} (s : Bool) (y : Node N → ℝ) (i : Node N) : ℝ :=
  inverseWidth N s i.val * (y i - y (left i))

def rightSlope {N : ℕ} (s : Bool) (y : Node N → ℝ) (i : Node N) : ℝ :=
  inverseWidth N s (i.val+1) * (y (right i) - y i)

def shape {N : ℕ} (s : Bool) (i : Node N) : ℝ := (ReachedWords.shape N s i.val : ℝ)

def polynomial (N : ℕ) (q l r : ℝ) : ℝ :=
  4*N*q - (r-l)/80 + q*(l^2+r^2)*(spacing N/160)

/-- The unrounded physical face flux divided by the quantum. The two cell
means are `1+(h/4)*l` and `1+(h/4)*r`, at the actual incoming slopes. -/
theorem polynomial_from_physical {N : ℕ} (width : 0 < N) (q l r : ℝ) :
    let δ := spacing N/4
    let L := 1+δ*l
    let R := 1+δ*r
    (q*(1+((L-1)^2+(R-1)^2)/40) - (R-L)/80)/δ = polynomial N q l r := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast width.ne'
  dsimp [polynomial, spacing]
  field_simp
  ring

def raw {N : ℕ} (s : Bool) (y : Node N → ℝ) (i : Node N) : ℝ :=
  if Boundary i then 0 else polynomial N (shape s i) (leftSlope s y i) (rightSlope s y i)

def rounded (N j : ℕ) (i : Node N) : ℝ := ((ReachedWords.reached N j).getD i.val 0 : ℝ)

def ideal (N : ℕ) : ℕ → Node N → ℝ
  | 0 => 0
  | j+1 =>
    let s : Bool := j%2=1
    let y := ideal N j
    (remap N s).val *ᵥ (y - raw s y)

def outgoing (N j : ℕ) : State N := ⟨rounded N j, ideal N j⟩

def reachedWord (N j : ℕ) (i : Node N) : ℝ :=
  (ReachedWords.word (ReachedWords.operand N j i.val) : ℝ)

/-- Each column has its own frozen flux. `s*N` is the fraction of a full
window actually elapsed. -/
def «partial» (N j : ℕ) (s : ℝ) : State N :=
  ⟨fun i => rounded N j i - (s*N)*reachedWord N j i,
   fun i => ideal N j i - (s*N)*raw (j%2=1) (ideal N j) i⟩

theorem partial_zero (N j : ℕ) : «partial» N j 0 = outgoing N j := by
  simp [«partial», outgoing]

theorem outgoing_zero_response (N : ℕ) : (outgoing N 0).response = 0 := by
  funext i
  have hi : i.val < N+1 := i.isLt
  simp [State.response, outgoing, rounded, ideal, ReachedWords.reached, List.getD_eq_getElem?_getD,
    hi]

theorem rounded_operand (N j : ℕ) (i : Node N) :
    (ReachedWords.operand N j i.val : ℝ) = raw (j%2=1) (rounded N j) i := by
  by_cases pin : Boundary i
  · have out : i.val = 0 ∨ N ≤ i.val := by rcases pin with h|h <;> omega
    simp only [ReachedWords.operand, if_pos out, raw, if_pos pin, Rat.cast_zero]
  · have out : ¬(i.val = 0 ∨ N ≤ i.val) := by have := i.isLt; unfold Boundary at pin; omega
    simp only [ReachedWords.operand, if_neg out, raw, if_neg pin,
      ReachedWords.interiorOperand, ReachedWords.fluxOperand, ReachedWords.slope,
      polynomial, leftSlope, rightSlope, inverseWidth, rounded, left, right_val pin, shape, spacing]
    push_cast
    ring

def midpointLeft (N j : ℕ) (i : Node N) : ℝ :=
  spacing N * (leftSlope (j%2=1) (ideal N j) i + leftSlope (j%2=1) (rounded N j) i)/8

def midpointRight (N j : ℕ) (i : Node N) : ℝ :=
  spacing N * (rightSlope (j%2=1) (ideal N j) i + rightSlope (j%2=1) (rounded N j) i)/8

structure WindowTube (N j : ℕ) : Prop where
  bounds : ∀ i : Node N, ¬ Boundary i →
    |midpointLeft N j i| ≤ 24/25 ∧ |midpointRight N j i| ≤ 24/25

/-- The report's bound on the physical incoming means, in normalized slope
coordinates. It is imposed separately on the rounded and ideal histories. -/
def HistoryTube {N : ℕ} (j : ℕ) (y : Node N → ℝ) : Prop :=
  ∀ i, ¬ Boundary i →
    |spacing N * leftSlope (j%2=1) y i/4| ≤ 24/25 ∧
      |spacing N * rightSlope (j%2=1) y i/4| ≤ 24/25

theorem WindowTube.of_histories {N j : ℕ} (a : HistoryTube j (ideal N j))
    (b : HistoryTube j (rounded N j)) : WindowTube N j := by
  constructor
  intro i inside
  obtain ⟨al, ar⟩ := a i inside
  obtain ⟨bl, br⟩ := b i inside
  have average {x y : ℝ} (hx : |spacing N*x/4| ≤ 24/25) (hy : |spacing N*y/4| ≤ 24/25) :
      |spacing N*(x+y)/8| ≤ 24/25 := by
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith
  exact ⟨average al bl, average ar br⟩

private theorem shape_bounds {N : ℕ} (s : Bool) {i : Node N} (inside : ¬ Boundary i) :
    0 ≤ shape s i ∧ shape s i ≤ 1/8 := by
  have hi : i.val < N := by have := i.isLt; unfold Boundary at inside; omega
  let a := ReachedWords.coordinateNum s i.val
  let b := ReachedWords.coordinateDen s N
  have hb : 0 < b := by dsimp [b, ReachedWords.coordinateDen]; cases s <;> simp <;> omega
  have hab : a ≤ b := by dsimp [a, b, ReachedWords.coordinateNum, ReachedWords.coordinateDen]; cases s <;> simp <;> omega
  let x := (a : ℝ)/(b : ℝ)
  have x0 : 0 ≤ x := by unfold x; positivity
  have x1 : x ≤ 1 := (div_le_one (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
  have value : shape s i = x*(1-x)/2 := by
    dsimp [shape, ReachedWords.shape, x, a, b]
    push_cast
    rfl
  rw [value]
  exact ⟨by positivity [sub_nonneg.mpr x1], by nlinarith [sq_nonneg (x-1/2)]⟩

private theorem inverseWidth_bounds (N : ℕ) (s : Bool) (i : ℕ) :
    0 ≤ inverseWidth N s i ∧ inverseWidth N s i ≤ 3/2 := by
  unfold inverseWidth ReachedWords.slopeMultiplier
  split_ifs <;> norm_num

def coeffL (N j : ℕ) (i : Node N) : ℝ := 1/80 + shape (j%2=1) i * midpointLeft N j i /20
def coeffR (N j : ℕ) (i : Node N) : ℝ := 1/80 - shape (j%2=1) i * midpointRight N j i /20

def alpha (N j : ℕ) (s : ℝ) (i : Node N) : ℝ :=
  if Boundary i then 0 else s*N * inverseWidth N (j%2=1) i.val * coeffL N j i
def beta (N j : ℕ) (s : ℝ) (i : Node N) : ℝ :=
  if Boundary i then 0 else s*N * inverseWidth N (j%2=1) (i.val+1) * coeffR N j i

private theorem weights {N j : ℕ} {s : ℝ} (width : 0 < N) (s0 : 0 ≤ s)
    (sle : s ≤ spacing N) (tube : WindowTube N j) (i : Node N) :
    0 ≤ alpha N j s i ∧ 0 ≤ beta N j s i ∧ alpha N j s i + beta N j s i ≤ 1 := by
  by_cases pin : Boundary i
  · simp [alpha, beta, pin]
  have scale0 : 0 ≤ s*(N : ℝ) := by positivity
  have scale1 : s*(N : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_right sle (Nat.cast_nonneg N)).trans_eq
    (spacing_mul_width width)
  obtain ⟨l, r⟩ := tube.bounds i pin
  obtain ⟨q0, q1⟩ := shape_bounds (j%2=1) pin
  have control {m : ℝ} (hm : |m| ≤ 24/25) : |shape (j%2=1) i*m| ≤ 3/25 := by
    rw [abs_mul, abs_of_nonneg q0]
    calc
      _ ≤ (1/8)*(24/25) := mul_le_mul q1 hm (abs_nonneg m) (by norm_num)
      _ = _ := by norm_num
  have ml := abs_le.mp (control l)
  have mr := abs_le.mp (control r)
  have cl : 0 ≤ coeffL N j i ∧ coeffL N j i ≤ 1/20 := by unfold coeffL; constructor <;> linarith
  have cr : 0 ≤ coeffR N j i ∧ coeffR N j i ≤ 1/20 := by unfold coeffR; constructor <;> linarith
  have bound (k : ℕ) {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1/20) :
      0 ≤ s*N*inverseWidth N (j%2=1) k*c ∧ s*N*inverseWidth N (j%2=1) k*c ≤ 1/2 := by
    have hw := inverseWidth_bounds N (j%2=1) k
    refine ⟨mul_nonneg (mul_nonneg scale0 hw.1) hc.1, ?_⟩
    calc
      _ ≤ (1*(3/2))*(1/20) :=
        mul_le_mul (mul_le_mul scale1 hw.2 hw.1 zero_le_one) hc.2 hc.1 (by norm_num)
      _ ≤ _ := by norm_num
  have leftBound := bound i.val cl
  have rightBound := bound (i.val+1) cr
  simp only [alpha, beta, if_neg pin]
  exact ⟨leftBound.1, rightBound.1, by linarith [leftBound.2, rightBound.2]⟩

def evolution (N j : ℕ) (s : ℝ) (width : 0 < N) (s0 : 0 ≤ s)
    (sle : s ≤ spacing N) (tube : WindowTube N j) : Blocks.Evolution (Node N) where
  transport := transportRow (alpha N j s) (beta N j s)
    (fun i => (weights width s0 sle tube i).1)
    (fun i => (weights width s0 sle tube i).2.1)
    (fun i => (weights width s0 sle tube i).2.2)
  residual i := (ReachedWords.residual (ReachedWords.operand N j i.val) : ℝ)
  abs_residual_le i := by
    have h := (Rat.cast_le (K := ℝ)).mpr (ReachedWords.residual_bound (ReachedWords.operand N j i.val))
    simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

theorem evolution_action (N j : ℕ) (s : ℝ) (width : 0 < N) (s0 : 0 ≤ s)
    (sle : s ≤ spacing N) (tube : WindowTube N j) (x : Node N → ℝ) (i : Node N) :
    ((evolution N j s width s0 sle tube).transport.val *ᵥ x) i =
      alpha N j s i * x (left i) + (1-alpha N j s i-beta N j s i)*x i +
        beta N j s i * x (right i) := row_action _ _ _ _

theorem evolution_residual (N j : ℕ) (s : ℝ) (width : 0 < N) (s0 : 0 ≤ s)
    (sle : s ≤ spacing N) (tube : WindowTube N j) (i : Node N) :
    (evolution N j s width s0 sle tube).residual i =
      (ReachedWords.residual (ReachedWords.operand N j i.val) : ℝ) := rfl

/-- Subtract the two nonlinear operand evaluations at this reached face.
The quadratic terms factor through the actual midpoint slopes. -/
private theorem secant {N j : ℕ} {i : Node N} (inside : ¬ Boundary i) :
    raw (j%2=1) (ideal N j) i - raw (j%2=1) (rounded N j) i =
      coeffL N j i * (leftSlope (j%2=1) (ideal N j) i-leftSlope (j%2=1) (rounded N j) i) -
      coeffR N j i * (rightSlope (j%2=1) (ideal N j) i-rightSlope (j%2=1) (rounded N j) i) := by
  simp only [raw, if_neg inside, coeffL, coeffR, midpointLeft, midpointRight, polynomial]
  ring

private theorem scalar_response (h t s fI fB k a b gL gR iL iC iR bL bC bR : ℝ)
    (duration : h*t = s)
    (flux : fI-fB = a*(gL*(iC-iL)-gL*(bC-bL)) - b*(gR*(iR-iC)-gR*(bR-bC))) :
    h*((iC-t*fI)-(bC-t*k)) =
      (t*gL*a)*(h*(iL-bL)) + (1-t*gL*a-t*gR*b)*(h*(iC-bC)) +
        (t*gR*b)*(h*(iR-bR)) + s*(k-fB) := by
  rw [← duration]
  linear_combination -(h*t)*flux

theorem partial_response (N j : ℕ) (s : ℝ) (width : 0 < N) (s0 : 0 ≤ s)
    (sle : s ≤ spacing N) (tube : WindowTube N j) :
    («partial» N j s).response =
      (evolution N j s width s0 sle tube).transport.val *ᵥ (outgoing N j).response +
        s • (evolution N j s width s0 sle tube).residual := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, evolution_action, evolution_residual,
    State.response, «partial», outgoing, Pi.sub_apply]
  have residual : (ReachedWords.residual (ReachedWords.operand N j i.val) : ℝ) =
      reachedWord N j i - raw (j%2=1) (rounded N j) i := by
    unfold reachedWord ReachedWords.residual
    rw [Rat.cast_sub, Rat.cast_intCast, rounded_operand]
  rw [residual]
  by_cases pin : Boundary i
  · have out : i.val = 0 ∨ N ≤ i.val := by rcases pin with h|h <;> omega
    simp only [raw, if_pos pin, reachedWord, ReachedWords.operand, if_pos out,
      ReachedWords.word_zero, Int.cast_zero, alpha, beta]
    ring
  · have duration : spacing N * (s*(N : ℝ)) = s := by
      rw [mul_left_comm, spacing_mul_width width, mul_one]
    simp only [alpha, beta, if_neg pin]
    exact scalar_response _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ duration (secant pin)

theorem incoming_rounded (N j : ℕ) (width : 0 < N) (i : Node N) :
    ((ReachedWords.incoming N j).getD i.val 0 : ℝ) = («partial» N j (spacing N)).rounded i := by
  rw [ReachedWords.incoming_value]
  simp only [«partial», spacing_mul_width width, one_mul, rounded, reachedWord,
    Rat.cast_sub, Rat.cast_intCast]

theorem rounded_remap (N j : ℕ) (width : 0 < N) :
    (outgoing N (j+1)).rounded = (remap N (j%2=1)).val *ᵥ («partial» N j (spacing N)).rounded := by
  have incoming : («partial» N j (spacing N)).rounded =
      fun k : Node N => ((ReachedWords.incoming N j).getD k.val 0 : ℝ) :=
    funext fun k => (incoming_rounded N j width k).symm
  rw [incoming]
  funext i
  rw [remap_action]
  change ((ReachedWords.reached N (j+1)).getD i.val 0 : ℝ) = _
  rw [ReachedWords.reached_succ_value]
  by_cases pin : Boundary i
  · have wall : i.val = 0 ∨ i.val = N := pin
    simp only [if_pos pin, if_pos wall]
  · have inside : ¬(i.val = 0 ∨ i.val = N) := pin
    simp only [if_neg pin, if_neg inside, ReachedWords.interiorRemap, left, right_val pin]
    split_ifs <;> push_cast <;> rfl

theorem ideal_remap (N j : ℕ) (width : 0 < N) :
    (outgoing N (j+1)).ideal = (remap N (j%2=1)).val *ᵥ («partial» N j (spacing N)).ideal := by
  simp only [outgoing, ideal, «partial», spacing_mul_width width, one_mul]
  rfl

theorem remap_response (N j : ℕ) (width : 0 < N) :
    (outgoing N (j+1)).response = (remap N (j%2=1)).val *ᵥ («partial» N j (spacing N)).response := by
  simp only [State.response, Matrix.mulVec_smul, Matrix.mulVec_sub, rounded_remap N j width,
    ideal_remap N j width]

theorem outgoing_pinned (N j : ℕ) (i : Node N) (pin : Boundary i) :
    (outgoing N j).rounded i = 0 ∧ (outgoing N j).ideal i = 0 := by
  constructor
  · change ((ReachedWords.reached N j).getD i.val 0 : ℝ) = 0
    rcases pin with h|h
    · simp only [h, ReachedWords.reached_first, Rat.cast_zero]
    · simp only [h, ReachedWords.reached_last, Rat.cast_zero]
  · change ideal N j i = 0
    induction j with
    | zero => rfl
    | succ j ih => simp only [ideal, remap_action, if_pos pin, Pi.sub_apply, raw, sub_zero, ih]

theorem partial_pinned (N j : ℕ) (s : ℝ) (i : Node N) (pin : Boundary i) :
    («partial» N j s).rounded i = 0 ∧ («partial» N j s).ideal i = 0 := by
  obtain ⟨br, ir⟩ := outgoing_pinned N j i pin
  change rounded N j i = 0 at br
  change ideal N j i = 0 at ir
  have nilWord : reachedWord N j i = 0 := by
    rcases pin with h|h <;> simp [reachedWord, h, ReachedWords.word_zero]
  simp [«partial», raw, pin, nilWord, br, ir]

end
end Navier.ReachedBlockOrbit.Orbit
