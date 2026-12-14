import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessReplay
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessDigits

/-! Recover rounded five-cell energy from repeated one-dimensional moments of separated terms. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessTensor

open RangeCertificate WitnessPacked Finset
open RectangularSweep (Cell)

/-- An integer modal row with a common dyadic denominator. The row defines its own extension
outside its stored indices. -/
structure Axis where
  exponent : ℕ
  numerator : ℕ → ℤ

def Axis.value (a : Axis) (i : ℕ) : ℚ := (a.numerator i : ℚ)/2^a.exponent

/-- Use the common, zero-extended packet decoder on every RT cap. -/
def Axis.ofVector (v : WitnessDigits.Vector) (exponent : ℕ) : Axis := ⟨exponent, v.at⟩

/-- Axis IDs index a shared bank; the rational scalar may include the spectral center. -/
structure Term (ι : Type*) where
  scale : ℚ
  x : ι
  y : ι

abbrev Terms (ι : Type*) := Cell → Bool → List (Term ι)

/-- Exact integer numerator of a rounded coordinate contraction on its true RT cap. -/
def numerator (D n : ℕ) (a b : Axis) : ℤ :=
  weightedNumerator (legendreWeightNumerator D) a.numerator b.numerator n

theorem numerator_comm (D n : ℕ) (a b : Axis) : numerator D n a b = numerator D n b a := by
  unfold numerator
  simp only [weightedNumerator_eq]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The rational contraction obtained from an integer cache entry. -/
def scaled (D : ℕ) (a b : Axis) (z : ℤ) : ℚ :=
  (z : ℚ)/((D : ℚ)*2^(a.exponent+b.exponent))

theorem scaled_numerator (D n : ℕ) (a b : Axis) :
    scaled D a b (numerator D n a b) =
      ∑ i : Fin n, roundedWeight D i * a.value i * b.value i := by
  change dyadicWeightedDot _ _ _ _ _ _ _ = _
  rw [dyadicWeightedDot_eq]
  exact (Fin.sum_univ_eq_sum_range (fun i => roundedWeight D i * a.value i * b.value i) _).symm

/-- One slot of a signed list. Repeated terms occupy distinct positions. -/
def atSlot {ι : Type*} (axes : ι → Axis) (ts : List (Term ι)) (i j : ℕ) : ℚ :=
  (ts.map (fun t => (t.scale * (axes t.x).value i) * (axes t.y).value j)).sum

/-- The first component uses `(k+2, k+1)` slots; the second component uses `(k+1, k+2)`. -/
def coeff {ι : Type*} {k : ℕ} (axes : ι → Axis) (terms : Terms ι) (s : Slot k) : ℚ :=
  match s.2 with
  | .inl (i,j) => atSlot axes (terms s.1 false) i j
  | .inr (i,j) => atSlot axes (terms s.1 true) i j

def addTerms {ι : Type*} (ts us : Terms ι) : Terms ι := fun c b => ts c b ++ us c b

def scaleTerms {ι : Type*} (r : ℚ) (ts : Terms ι) : Terms ι :=
  fun c b => (ts c b).map (fun t => {t with scale := r*t.scale})

theorem coeff_add {ι : Type*} (k : ℕ) (axes : ι → Axis) (ts us : Terms ι) :
    coeff (k := k) axes (addTerms ts us) = coeff axes ts + coeff axes us := by
  funext s
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩ <;> simp [coeff,addTerms,atSlot]

private theorem atSlot_scale {ι : Type*} (axes : ι → Axis) (ts : List (Term ι))
    (r : ℚ) (i j : ℕ) :
    atSlot axes (ts.map (fun t => {t with scale := r*t.scale})) i j = r*atSlot axes ts i j := by
  unfold atSlot
  rw [List.map_map,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  change (r*t.scale)*(axes t.x).value i*(axes t.y).value j =
    r*(t.scale*(axes t.x).value i*(axes t.y).value j)
  ring

theorem coeff_scale {ι : Type*} (k : ℕ) (axes : ι → Axis) (r : ℚ) (ts : Terms ι) :
    coeff (k := k) axes (scaleTerms r ts) = r • coeff axes ts := by
  funext s
  rcases s with ⟨c,⟨i,j⟩ | ⟨i,j⟩⟩ <;>
    simp only [coeff,scaleTerms,Pi.smul_apply,smul_eq_mul,atSlot_scale]

def xLength (k : ℕ) (b : Bool) : ℕ := if b then k+1 else k+2
def yLength (k : ℕ) (b : Bool) : ℕ := if b then k+2 else k+1

/-- One ordered pair of tensor terms, using the integer entries of the two coordinate caches. -/
def pair {ι : Type*} (D nx ny : ℕ) (axes : ι → Axis) (dot : ℕ → ι → ι → ℤ)
    (t u : Term ι) : ℚ :=
  (t.scale*u.scale)*scaled D (axes t.x) (axes u.x) (dot nx t.x u.x)*
    scaled D (axes t.y) (axes u.y) (dot ny t.y u.y)

/-- Each ordered pair contributes, including both orders of a cross term and the diagonal. -/
def block {ι : Type*} (D nx ny : ℕ) (axes : ι → Axis) (dot : ℕ → ι → ι → ℤ)
    (ts : List (Term ι)) : ℚ :=
  (ts.map (fun t => (ts.map (pair D nx ny axes dot t)).sum)).sum

def assembled {ι : Type*} (k D : ℕ) (axes : ι → Axis) (terms : Terms ι)
    (dot : ℕ → ι → ι → ℤ) : ℚ :=
  ∑ c : Cell, (if c = 0 then 1 else 1/4 : ℚ) *
    (block D (xLength k false) (yLength k false) axes dot (terms c false) +
      block D (xLength k true) (yLength k true) axes dot (terms c true))

/-- Only entries actually read by the selected cell and component need certificates. -/
def Checked {ι : Type*} (k D : ℕ) (axes : ι → Axis) (terms : Terms ι)
    (dot : ℕ → ι → ι → ℤ) : Prop :=
  ∀ c b, ∀ t ∈ terms c b, ∀ u ∈ terms c b,
    dot (xLength k b) t.x u.x = numerator D (xLength k b) (axes t.x) (axes u.x) ∧
    dot (yLength k b) t.y u.y = numerator D (yLength k b) (axes t.y) (axes u.y)

/-- A shared set of forward and weight-reversed bindings for a single cap of length `m+1`.
The width proof may use a uniform magnitude bound over the axis bank. -/
structure Cap {ι : Type*} (D bits m : ℕ) (axes : ι → Axis) where
  positive : 0 < bits
  forward : (p : ι) → Binding bits (m+1) (axes p).numerator
  backward : (q : ι) → Binding bits (m+1)
    (reversed m (fun i => legendreWeightNumerator D i * (axes q).numerator i))
  width : ∀ p q, (m+1)*(forward p).bound*(backward q).bound < 2^(bits-1)

def Cap.entry {ι : Type*} {D bits m : ℕ} {axes : ι → Axis} (p : Cap D bits m axes)
    (a b : ι) : ℤ := WitnessPacked.center bits m (p.forward a).value (p.backward b).value

theorem Cap.entry_eq {ι : Type*} {D bits m : ℕ} {axes : ι → Axis} (p : Cap D bits m axes)
    (a b : ι) : p.entry a b = numerator D (m+1) (axes a) (axes b) :=
  weightedDot p.positive _ _ _ (p.forward a) (p.backward b) (p.width a b)

/-- Dispatch between the two actual RT lengths. Other lengths are never read by `assembled`. -/
def twoCaps {ι : Type*} (k : ℕ) (short long : ι → ι → ℤ) (n : ℕ) : ι → ι → ℤ :=
  if n = k+1 then short else long

theorem checked_twoCaps {ι : Type*} (k D : ℕ) (axes : ι → Axis) (terms : Terms ι)
    (short long : ι → ι → ℤ)
    (hs : ∀ a b, short a b = numerator D (k+1) (axes a) (axes b))
    (hl : ∀ a b, long a b = numerator D (k+2) (axes a) (axes b)) :
    Checked k D axes terms (twoCaps k short long) := by
  intro c b t _ u _
  cases b <;> simp [xLength,yLength,twoCaps,hs,hl]

private theorem scaled_x {ι : Type*} (D nx : ℕ) (axes : ι → Axis) (t u : Term ι) :
    ∑ i : Fin nx, roundedWeight D i*(t.scale*(axes t.x).value i)*(u.scale*(axes u.x).value i) =
      (t.scale*u.scale)*scaled D (axes t.x) (axes u.x) (numerator D nx (axes t.x) (axes u.x)) := by
  rw [scaled_numerator, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact finite tensor separation for a component, including every overlap of two terms. -/
theorem block_eq {ι : Type*} (D nx ny : ℕ) (axes : ι → Axis) (ts : List (Term ι))
    (dot : ℕ → ι → ι → ℤ)
    (valid : ∀ t ∈ ts, ∀ u ∈ ts,
      dot nx t.x u.x = numerator D nx (axes t.x) (axes u.x) ∧
      dot ny t.y u.y = numerator D ny (axes t.y) (axes u.y)) :
    (∑ i : Fin nx, ∑ j : Fin ny, roundedWeight D i * roundedWeight D j *
      (atSlot axes ts i j)^2) = block D nx ny axes dot ts := by
  unfold atSlot block pair
  simp only [← Fin.sum_univ_fun_getElem, sq]
  have reassoc (w z : ℚ) : w*(z*z) = w*z*z := (mul_assoc _ _ _).symm
  simp_rw [reassoc]
  rw [separated_moment]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  obtain ⟨hx,hy⟩ := valid _ (List.getElem_mem t.isLt) _ (List.getElem_mem u.isLt)
  rw [hx,hy,← scaled_numerator,scaled_x]

/-- The exact five-cell tensor identity. The two component lengths follow the original RT slots. -/
theorem energy_eq_checked {ι : Type*} (k D : ℕ) (axes : ι → Axis) (terms : Terms ι)
    (dot : ℕ → ι → ι → ℤ) (valid : Checked k D axes terms dot) :
    energy univ (roundedWeight D) (fun s : Slot k => (degrees s.2).1) (fun s => (degrees s.2).2)
      (fun s => if s.1 = 0 then 1 else 1/4) (coeff axes terms) = assembled k D axes terms dot := by
  unfold energy assembled
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_add]
  simp only [coeff, degrees, xLength, yLength, Bool.false_eq_true, ↓reduceIte]
  rw [← block_eq D (k+2) (k+1) axes (terms c false) dot (valid c false),
      ← block_eq D (k+1) (k+2) axes (terms c true) dot (valid c true)]
  simp only [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

/-- The dedicated replay's actual squared energy with its fixed 40-bit denominator. -/
theorem roundedEnergy_eq_checked {ι : Type*} (k : ℕ) (axes : ι → Axis) (terms : Terms ι)
    (dot : ℕ → ι → ι → ℤ) (valid : Checked k WitnessReplay.denominator axes terms dot) :
    WitnessReplay.roundedEnergy (k := k) (coeff axes terms) =
      assembled k WitnessReplay.denominator axes terms dot :=
  energy_eq_checked k WitnessReplay.denominator axes terms dot valid

/-- The two shared packed banks suffice for all term pairs in the complete rounded energy. -/
theorem roundedEnergy_eq_packed {ι : Type*} {k smallBits largeBits : ℕ} (axes : ι → Axis)
    (terms : Terms ι) (small : Cap WitnessReplay.denominator smallBits k axes)
    (large : Cap WitnessReplay.denominator largeBits (k+1) axes) :
    WitnessReplay.roundedEnergy (k := k) (coeff axes terms) =
      assembled k WitnessReplay.denominator axes terms (twoCaps k small.entry large.entry) :=
  roundedEnergy_eq_checked _ _ _ _ (checked_twoCaps _ _ _ _ _ _ small.entry_eq large.entry_eq)

def termExponent {ι : Type*} (axes : ι → Axis) (t : Term ι) : ℕ :=
  (axes t.x).exponent+(axes t.y).exponent

/-- Absorb both dyadic axis exponents in one rational coefficient per separated term. -/
def effectiveScale {ι : Type*} (axes : ι → Axis) (t : Term ι) : ℚ :=
  t.scale / 2^(termExponent axes t)

private theorem pair_factors {ι : Type*} (D nx ny : ℕ) (axes : ι → Axis) (dot : ℕ → ι → ι → ℤ)
    (t u : Term ι) :
    pair D nx ny axes dot t u = (effectiveScale axes t * effectiveScale axes u *
      (dot nx t.x u.x : ℚ) * (dot ny t.y u.y : ℚ))/(D : ℚ)^2 := by
  simp only [pair,scaled,effectiveScale,termExponent,pow_add,sq,div_eq_mul_inv,mul_inv_rev]
  ring

/-- If each term has integer weight on a common denominator B, an entire block can use
integer products over the common squared denominator D²B². -/
theorem pair_aligned {ι : Type*} (D nx ny : ℕ) (axes : ι → Axis) (dot : ℕ → ι → ι → ℤ)
    (t u : Term ι) (B : ℕ) (a b : ℤ)
    (ht : effectiveScale axes t = (a : ℚ)/B) (hu : effectiveScale axes u = (b : ℚ)/B) :
    pair D nx ny axes dot t u =
      ((a*b*dot nx t.x u.x*dot ny t.y u.y : ℤ) : ℚ)/((D : ℚ)^2*(B : ℚ)^2) := by
  rw [pair_factors,ht,hu]
  push_cast
  simp only [sq,div_eq_mul_inv,mul_inv_rev]
  ring

/-- A block may keep a common dyadic exponent E and shift each integer pair product to
that exponent, as in the compact replay's triangular table. -/
theorem pair_shifted {ι : Type*} (D nx ny : ℕ) (axes : ι → Axis) (dot : ℕ → ι → ι → ℤ)
    (t u : Term ι) (B E : ℕ) (a b : ℤ) (hD : D ≠ 0) (hB : B ≠ 0)
    (ht : t.scale = (a : ℚ)/B) (hu : u.scale = (b : ℚ)/B)
    (hE : termExponent axes t + termExponent axes u ≤ E) :
    pair D nx ny axes dot t u =
      (((a*b*dot nx t.x u.x*dot ny t.y u.y) <<< (E-(termExponent axes t+termExponent axes u))
        : ℤ) : ℚ)/((D : ℚ)^2*(B : ℚ)^2*2^E) := by
  have hpow : (2 : ℚ)^E = 2^(termExponent axes t)*2^(termExponent axes u)*
      2^(E-(termExponent axes t+termExponent axes u)) := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hb : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  rw [pair_factors,hpow,Int.shiftLeft_eq]
  simp only [effectiveScale,ht,hu,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  field_simp

/-- Prefix summation by the natural recursor keeps the integer certificate executable. -/
def intPrefix (f : ℕ → ℤ) (n : ℕ) : ℤ := Nat.rec 0 (fun i acc => acc+f i) n

private theorem prefix_eq_sum (f : ℕ → ℤ) (n : ℕ) : intPrefix f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [intPrefix]
  | succ n ih => change intPrefix f n + f n = _; rw [sum_range_succ,ih]

/-- Compute diagonal entries once and strict lower-triangle entries once. -/
def triangular (entry : ℕ → ℕ → ℤ) (n : ℕ) : ℤ :=
  Nat.rec 0 (fun i total => total+entry i i+2*intPrefix (entry i) i) n

theorem triangular_eq (entry : ℕ → ℕ → ℤ) (n : ℕ)
    (symm : ∀ i < n, ∀ j < n, entry i j = entry j i) :
    triangular entry n = ∑ i ∈ range n, ∑ j ∈ range n, entry i j := by
  induction n with
  | zero => simp [triangular]
  | succ n ih =>
    change triangular entry n + entry n n + 2*intPrefix (entry n) n = _
    rw [ih (fun i hi j hj => symm i (by omega) j (by omega)),prefix_eq_sum]
    simp only [sum_range_succ,sum_add_distrib]
    have ec : ∑ i ∈ range n, entry i n = ∑ i ∈ range n, entry n i := by
      apply sum_congr rfl
      intro i hi
      exact symm i (by have := mem_range.mp hi; omega) n (by omega)
    rw [ec]
    ring

private def mirrored (entry : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if j ≤ i then entry i j else entry j i

private theorem triangular_mirrored (entry : ℕ → ℕ → ℤ) (n : ℕ) :
    triangular (mirrored entry) n = triangular entry n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change triangular (mirrored entry) n + mirrored entry n n + 2*intPrefix (mirrored entry n) n =
      triangular entry n + entry n n + 2*intPrefix (entry n) n
    have hp : intPrefix (mirrored entry n) n = intPrefix (entry n) n := by
      rw [prefix_eq_sum,prefix_eq_sum]
      exact sum_congr rfl fun j hj => if_pos (mem_range.mp hj).le
    rw [ih,hp]
    simp [mirrored]

/-- Only the diagonal and strict lower triangle need integer entry certificates. Each can
be supplied symbolically from packed factors and their common scale. Entries above the
diagonal are never read or constrained. -/
theorem block_eq_triangular {ι : Type*} (D nx ny : ℕ) (axes : ι → Axis)
    (ts : List (Term ι)) (dot : ℕ → ι → ι → ℤ) (entry : ℕ → ℕ → ℤ) (Q : ℚ)
    (valid : ∀ t ∈ ts, ∀ u ∈ ts,
      dot nx t.x u.x = numerator D nx (axes t.x) (axes u.x) ∧
      dot ny t.y u.y = numerator D ny (axes t.y) (axes u.y))
    (lower : ∀ i j : Fin ts.length, j ≤ i → (entry i j : ℚ)/Q =
      pair D nx ny axes dot ts[i.val] ts[j.val]) :
    block D nx ny axes dot ts = (triangular entry ts.length : ℚ)/Q := by
  have symm (i j : ℕ) : mirrored entry i j = mirrored entry j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [mirrored, h.le,not_le.mpr h]
    · rfl
    · simp [mirrored, h.le,not_le.mpr h]
  have aligned (i j : Fin ts.length) :
      (mirrored entry i j : ℚ)/Q = pair D nx ny axes dot ts[i.val] ts[j.val] := by
    by_cases h : j ≤ i
    · rw [mirrored, if_pos (show j.val ≤ i.val from h)]
      exact lower i j h
    rw [mirrored, if_neg (show ¬ j.val ≤ i.val from h), lower j i (le_of_lt (lt_of_not_ge h))]
    have huv := valid _ (List.getElem_mem i.isLt) _ (List.getElem_mem j.isLt)
    have hvu := valid _ (List.getElem_mem j.isLt) _ (List.getElem_mem i.isLt)
    unfold pair scaled
    rw [huv.1,huv.2,hvu.1,hvu.2,numerator_comm D nx (axes ts[i.val].x) (axes ts[j.val].x),
      numerator_comm D ny (axes ts[i.val].y) (axes ts[j.val].y)]
    simp only [pow_add,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [← triangular_mirrored entry,triangular_eq _ _ (fun i _ j _ => symm i j)]
  have hf : (∑ i : Fin ts.length, ∑ j : Fin ts.length, mirrored entry i j) =
      ∑ i ∈ range ts.length, ∑ j ∈ range ts.length, mirrored entry i j := by
    simp_rw [Fin.sum_univ_eq_sum_range]
    exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range ts.length, mirrored entry i j) _
  rw [← hf]
  unfold block
  simp only [← Fin.sum_univ_fun_getElem, Int.cast_sum, Finset.sum_div]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => (aligned i j).symm))

/-- Substitute one independently checked energy for each of the ten physical blocks. -/
theorem roundedEnergy_of_blocks {ι : Type*} (k : ℕ) (axes : ι → Axis) (terms : Terms ι)
    (dot : ℕ → ι → ι → ℤ) (valid : Checked k WitnessReplay.denominator axes terms dot)
    (value : Cell → Bool → ℚ)
    (blocks : ∀ c b, block WitnessReplay.denominator (xLength k b) (yLength k b)
      axes dot (terms c b) = value c b) :
    WitnessReplay.roundedEnergy (k := k) (coeff axes terms) =
      ∑ c : Cell, (if c = 0 then 1 else 1/4 : ℚ) * (value c false+value c true) := by
  rw [roundedEnergy_eq_checked k axes terms dot valid]
  unfold assembled
  simp only [blocks]

namespace Control

/-- The two IDs select shifted-Legendre modes zero and one. -/
def axes (one : Bool) : Axis :=
  ⟨0, fun i => if i = (if one then 1 else 0) then 1 else 0⟩

/-- The two coarse terms overlap in the first component. The fine term belongs to the
second component and uses its extra y slot. -/
def terms (c : Cell) (b : Bool) : List (Term Bool) :=
  if c = 0 ∧ b = false then [⟨2,true,false⟩, ⟨-1,true,false⟩]
  else if c = 1 ∧ b = true then [⟨1,false,true⟩] else []

/-- At denominator 12 the coordinate masses are exactly 1 and 1/3. The signed coarse
contribution is 1/3 and the fine contribution is 1/12. -/
theorem overlap : assembled 0 12 axes terms (fun n a b => numerator 12 n (axes a) (axes b)) =
    5/12 := by decide +kernel

/-- The upper-right entry is deliberately different from its transpose. -/
def lowerTable (i j : ℕ) : ℤ :=
  if i < j then 17013 else if i = 0 then 192 else if j = 0 then -96 else 48

/-- The lower triangular ledger for the two overlapping coarse terms recovers the same
physical block using three entries. -/
theorem lower_table_control :
    block 12 2 1 axes (fun n a b => numerator 12 n (axes a) (axes b)) (terms 0 false) =
      (triangular lowerTable 2 : ℚ)/144 ∧ triangular lowerTable 2 = 48 := by
  constructor
  · exact block_eq_triangular 12 2 1 axes (terms 0 false) _ lowerTable 144
      (fun _ _ _ _ => ⟨rfl,rfl⟩) (by decide +kernel)
  · decide +kernel

end Control

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.SelectedBand.WitnessTensor
