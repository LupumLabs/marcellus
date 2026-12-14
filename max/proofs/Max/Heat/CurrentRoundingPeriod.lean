import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Floor
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Floor/ceiling quantization on a signed simple current cycle

The balance matrix keeps every original row. A cycle registers distinct cells and
faces and checks each selected incidence column against its two signed endpoints.
Other columns can be arbitrary. An integral background may carry nonzero port
inflows. Moving through a fraction of the cycle leaves these balances unchanged.

For unrestricted support and integral incidence/cut data, universal rounding is
equivalent to lattice saturation on every independent subset of the joint matrix
columns. An integer left inverse on a subset certifies its saturation.
-/

namespace Max.CurrentRoundingPeriod

open Matrix

set_option autoImplicit false

variable {V E : Type*}

def castCurrent (z : E → ℤ) : E → ℚ := fun e => (z e : ℚ)

@[simp] theorem castCurrent_zero : castCurrent (0 : E → ℤ) = 0 := by
  funext e
  simp [castCurrent]

theorem castCurrent_add (a b : E → ℤ) : castCurrent (a + b) = castCurrent a + castCurrent b :=
  funext fun e => Int.cast_add (a e) (b e)

theorem castCurrent_dotProduct [Fintype E] (cut z : E → ℤ) :
    castCurrent cut ⬝ᵥ castCurrent z = ((cut ⬝ᵥ z : ℤ) : ℚ) := by
  simp [dotProduct, castCurrent, Int.cast_sum]

/-- Both endpoint choices are allowed on each face, including a signed half tie. -/
def InBrackets (q : E → ℚ) (z : E → ℤ) : Prop :=
  ∀ e, ⌊q e⌋ ≤ z e ∧ z e ≤ ⌈q e⌉

/-- An oriented, closed traversal may use a stored face in either direction. -/
def orient {R : Type*} [Neg R] (forward : Bool) (x : R) : R :=
  if forward then x else -x

private theorem orient_twice {R : Type*} [AddGroup R] (b : Bool) (x : R) :
    orient b (orient b x) = x := by cases b <;> simp [orient]

private theorem orient_mul (b : Bool) (x y : ℚ) :
    orient b x * orient b y = x * y := by cases b <;> simp [orient]

/-- The incidence convention is outward at the tail and inward at the head. -/
structure SignedCycle [DecidableEq V] (A : Matrix V E ℚ) (n : ℕ) where
  cell : Fin (n + 1) ↪ V
  face : Fin (n + 1) ↪ E
  forward : Fin (n + 1) → Bool
  column : ∀ v i, A v (face i) = orient (forward i)
    ((if cell i = v then 1 else 0) - (if cell (finRotate _ i) = v then 1 else 0))

namespace SignedCycle

variable [DecidableEq V] [DecidableEq E] {A : Matrix V E ℚ} {n : ℕ} (C : SignedCycle A n)

/-- Extend traversal amplitudes by zero to the entire face set, restoring stored signs. -/
def flow {R : Type*} [AddCommGroup R] (x : Fin (n + 1) → R) (e : E) : R :=
  ∑ i, if C.face i = e then orient (C.forward i) (x i) else 0

@[simp] theorem flow_face {R : Type*} [AddCommGroup R] (x : Fin (n + 1) → R) (i) :
    C.flow x (C.face i) = orient (C.forward i) (x i) := by
  simp [flow, C.face.injective.eq_iff]

theorem flow_off {R : Type*} [AddCommGroup R] (x : Fin (n + 1) → R) {e : E}
    (off : ∀ i, C.face i ≠ e) : C.flow x e = 0 := by
  simp [flow, off]

/-- One full turn in the stored integer coordinates. -/
def unitCurrent : E → ℤ := C.flow (fun _ => 1)

@[simp] theorem unitCurrent_face (i) :
    C.unitCurrent (C.face i) = orient (C.forward i) (1 : ℤ) := C.flow_face _ i

theorem unitCurrent_off {e : E} (off : ∀ i, C.face i ≠ e) :
    C.unitCurrent e = 0 := C.flow_off _ off

private theorem unit_values (e : E) :
    C.unitCurrent e = 0 ∨ C.unitCurrent e = 1 ∨ C.unitCurrent e = -1 := by
  by_cases h : ∃ i, C.face i = e
  · obtain ⟨i, rfl⟩ := h
    cases h : C.forward i <;> simp [h, orient]
  · exact Or.inl (C.unitCurrent_off (not_exists.mp h))

theorem constant_flow (a : ℚ) : C.flow (fun _ => a) = a • castCurrent C.unitCurrent := by
  funext e
  by_cases h : ∃ i, C.face i = e
  · obtain ⟨i, rfl⟩ := h
    cases h : C.forward i <;> simp [castCurrent, h, orient]
  · simp [C.flow_off _ (not_exists.mp h), castCurrent, C.unitCurrent_off (not_exists.mp h)]

variable [Fintype E]

private theorem row_flow (x : Fin (n + 1) → ℚ) (v : V) :
    (A *ᵥ C.flow x) v = (∑ i, if C.cell i = v then x i else 0) -
      ∑ i, if C.cell (finRotate _ i) = v then x i else 0 := by
  simp only [mulVec, dotProduct, flow, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, C.column, orient_mul, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]

theorem balanced_constant (a : ℚ) : A *ᵥ C.flow (fun _ => a) = 0 := by
  funext v
  rw [C.row_flow]
  exact sub_eq_zero.mpr (Equiv.sum_comp (finRotate _) (fun j => if C.cell j = v then a else 0)).symm

theorem balanced_unit : A *ᵥ castCurrent C.unitCurrent = 0 := by
  simpa [C.constant_flow] using C.balanced_constant 1

private theorem row_at_cell (x : Fin (n + 1) → ℚ) (i) :
    (A *ᵥ C.flow x) (C.cell i) = x i - x ((finRotate _).symm i) := by
  rw [C.row_flow]
  simp only [C.cell.injective.eq_iff, Equiv.apply_eq_iff_eq_symm_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- On the registered support, the full balance kernel is exactly the line of
signed cycle flows. The conclusion follows from the original cell rows. -/
theorem supported_balanced_iff (q : E → ℚ) (support : ∀ e, (∀ i, C.face i ≠ e) → q e = 0) :
    A *ᵥ q = 0 ↔ ∃ a : ℚ, q = a • castCurrent C.unitCurrent := by
  constructor
  · intro balanced
    let x := fun i => orient (C.forward i) (q (C.face i))
    have eq : C.flow x = q := by
      funext e
      by_cases h : ∃ i, C.face i = e
      · obtain ⟨i, rfl⟩ := h
        exact (C.flow_face x i).trans (orient_twice _ _)
      · exact (C.flow_off x (not_exists.mp h)).trans (support e (not_exists.mp h)).symm
    have step (i) : x (finRotate _ i) = x i := by
      have h := C.row_at_cell x (finRotate _ i)
      rw [eq, balanced, Equiv.symm_apply_apply] at h
      exact sub_eq_zero.mp h.symm
    have constant (i) : x i = x 0 := by
      induction i using Fin.induction with
      | zero => rfl
      | succ j ih =>
        have rot : finRotate _ j.castSucc = j.succ := finRotate_of_lt j.isLt
        exact (rot ▸ step j.castSucc).trans ih
    exact ⟨x 0, eq.symm.trans ((congrArg C.flow (funext constant)).trans (C.constant_flow _))⟩
  · rintro ⟨a, rfl⟩
    rw [mulVec_smul, C.balanced_unit, smul_zero]

/-- All points on this translated line share the reference's original balances. -/
def segment (base : E → ℤ) (t : ℚ) : E → ℚ := castCurrent base + t • castCurrent C.unitCurrent

theorem segment_balance (base : E → ℤ) (t : ℚ) :
    A *ᵥ C.segment base t = A *ᵥ castCurrent base := by
  simp [segment, mulVec_add, mulVec_smul, C.balanced_unit]

private theorem scalar_bracket {t : ℚ} (lo : 0 < t) (hi : t < 1) (base z u : ℤ)
    (unit : u = 0 ∨ u = 1 ∨ u = -1) :
    (⌊(base : ℚ) + t * u⌋ ≤ z ∧ z ≤ ⌈(base : ℚ) + t * u⌉) ↔
      z = base ∨ z = base + u := by
  have floor : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨lo.le, hi⟩
  have ceil : ⌈t⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by simpa using lo, by simpa using hi.le⟩
  rcases unit with rfl | rfl | rfl <;>
    simp [Int.floor_intCast_add, Int.ceil_intCast_add, Int.floor_neg, Int.ceil_neg, floor, ceil] <;>
    omega

omit [Fintype E] in
/-- At a strict interior fraction, each individual bracket allows precisely its two
stored endpoint values. All off-cycle faces are frozen at the background. -/
theorem brackets_iff (base z : E → ℤ) {t : ℚ} (lo : 0 < t) (hi : t < 1) :
    InBrackets (C.segment base t) z ↔ ∀ e, z e = base e ∨ z e = base e + C.unitCurrent e :=
  forall_congr' fun e => scalar_bracket lo hi _ _ _ (C.unit_values e)

/-- After imposing every balance, all individual endpoint choices coincide around
the traversal. Only the two complete translated cycle endpoints remain. -/
theorem balanced_roundings_iff (base z : E → ℤ) {t : ℚ} (lo : 0 < t) (hi : t < 1) :
    InBrackets (C.segment base t) z ∧ A *ᵥ castCurrent z = A *ᵥ C.segment base t ↔
      z = base ∨ z = base + C.unitCurrent := by
  rw [C.brackets_iff base z lo hi, C.segment_balance]
  constructor
  · rintro ⟨bracket, balance⟩
    let d := castCurrent z - castCurrent base
    have supp (e : E) (off : ∀ i, C.face i ≠ e) : d e = 0 := by
      have h := bracket e
      rw [C.unitCurrent_off off, add_zero, or_self] at h
      simp [d, castCurrent, h]
    have db : A *ᵥ d = 0 := by simp [d, mulVec_sub, balance]
    obtain ⟨a, ha⟩ := (C.supported_balanced_iff d supp).mp db
    have choice : a = 0 ∨ a = 1 := by
      have h := congrFun ha (C.face 0)
      have b := bracket (C.face 0)
      rcases b with b | b <;> cases s : C.forward 0 <;>
        simp [d, castCurrent, b, s, orient] at h <;>
        first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
    rcases choice with rfl | rfl
    · left
      funext e
      have h := congrFun ha e
      simpa [d, castCurrent, sub_eq_zero] using h
    · right
      funext e
      have h := congrFun ha e
      simp [d, castCurrent, sub_eq_iff_eq_add] at h
      exact_mod_cast (h.trans (add_comm _ _))
  · rintro (rfl | rfl)
    · exact ⟨fun _ => Or.inl rfl, rfl⟩
    · refine ⟨fun _ => Or.inr rfl, ?_⟩
      rw [castCurrent_add, mulVec_add, C.balanced_unit, add_zero]

end SignedCycle

/-- The integer vector must satisfy the independent brackets, every original balance
equation and the specified signed cut reading. -/
structure RoundsAt [Fintype E] (A : Matrix V E ℚ) (cut q : E → ℚ) (p : ℚ) (z : E → ℤ) : Prop where
  bracket : InBrackets q z
  balance : A *ᵥ castCurrent z = A *ᵥ q
  period : cut ⬝ᵥ castCurrent z = p

namespace SignedCycle

variable [DecidableEq V] [DecidableEq E] [Fintype E]
  {A : Matrix V E ℚ} {n : ℕ} (C : SignedCycle A n)

theorem segment_period (cut : E → ℚ) (base : E → ℤ) (t : ℚ) :
    cut ⬝ᵥ C.segment base t = cut ⬝ᵥ castCurrent base + t * (cut ⬝ᵥ castCurrent C.unitCurrent) := by
  simp [segment, dotProduct_add, dotProduct_smul]

/-- Exact set of attainable cut readings for arbitrary rational cut weights. -/
theorem attainable_period_iff (cut : E → ℚ) (base : E → ℤ) {t : ℚ}
    (lo : 0 < t) (hi : t < 1) (p : ℚ) :
    (∃ z, RoundsAt A cut (C.segment base t) p z) ↔
      p = cut ⬝ᵥ castCurrent base ∨ p = cut ⬝ᵥ castCurrent base + cut ⬝ᵥ castCurrent C.unitCurrent := by
  constructor
  · rintro ⟨z, hz⟩
    rcases (C.balanced_roundings_iff base z lo hi).mp ⟨hz.bracket, hz.balance⟩ with rfl | rfl
    · exact Or.inl hz.period.symm
    · exact Or.inr (by simpa [castCurrent_add, dotProduct_add] using hz.period.symm)
  · rintro (rfl | rfl)
    · have h := (C.balanced_roundings_iff base base lo hi).mpr (Or.inl rfl)
      exact ⟨_, h.1, h.2, rfl⟩
    · have h := (C.balanced_roundings_iff base (base + C.unitCurrent) lo hi).mpr (Or.inr rfl)
      exact ⟨_, h.1, h.2, by rw [castCurrent_add, dotProduct_add]⟩

/-- A strict interior rational point keeps its winding under bracketed integer
rounding exactly when the full cycle has zero winding. -/
theorem preserves_period_iff (cut : E → ℚ) (base : E → ℤ) {t : ℚ}
    (lo : 0 < t) (hi : t < 1) :
    (∃ z, RoundsAt A cut (C.segment base t) (cut ⬝ᵥ C.segment base t) z) ↔
      cut ⬝ᵥ castCurrent C.unitCurrent = 0 := by
  rw [C.attainable_period_iff cut base lo hi, C.segment_period]
  constructor
  · rintro (first | second)
    · exact (mul_eq_zero.mp (by linarith : t * (cut ⬝ᵥ castCurrent C.unitCurrent) = 0)).resolve_left lo.ne'
    · have h : (1 - t) * (cut ⬝ᵥ castCurrent C.unitCurrent) = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr hi).ne'
  · intro h
    simp [h]

private theorem small_integer_period {w b k : ℤ} {t : ℚ} (lo : 0 < t) (hi : t < 1)
    (small : |w| ≤ 1) (integral : (b : ℚ) + t * w = k) : w = 0 := by
  have bounds := abs_le.mp small
  have cases : w = -1 ∨ w = 0 ∨ w = 1 := by omega
  rcases cases with rfl | rfl | rfl
  · push_cast at integral
    have h₁ : b - 1 < k := by exact_mod_cast (show (b : ℚ) - 1 < k by linarith)
    have h₂ : k < b := by exact_mod_cast (show (k : ℚ) < b by linarith)
    omega
  · rfl
  · push_cast at integral
    have h₁ : b < k := by exact_mod_cast (show (b : ℚ) < k by linarith)
    have h₂ : k < b + 1 := by exact_mod_cast (show (k : ℚ) < b + 1 by linarith)
    omega

/-- For integral cut weights the unit bound on the cycle winding is sharp.
Every interior point with integral period admits a balance- and period-preserving
rounding exactly when the absolute cycle winding is at most one. If the winding
has greater magnitude, a fractional turn realizes period displacement one in its
own orientation and neither integral endpoint realizes this displacement. -/
theorem integer_period_criterion (cut base : E → ℤ) :
    (∀ t : ℚ, 0 < t → t < 1 → ∀ k : ℤ, castCurrent cut ⬝ᵥ C.segment base t = k →
      ∃ z, RoundsAt A (castCurrent cut) (C.segment base t) k z) ↔
      |cut ⬝ᵥ C.unitCurrent| ≤ 1 := by
  let w := cut ⬝ᵥ C.unitCurrent
  let b := cut ⬝ᵥ base
  have read (t : ℚ) : castCurrent cut ⬝ᵥ C.segment base t = (b : ℚ) + t * w := by
    rw [C.segment_period, castCurrent_dotProduct, castCurrent_dotProduct]
  constructor
  · intro rounds
    by_contra! h
    change 1 < |w| at h
    have hh : (1 : ℚ) < (|w| : ℤ) := by exact_mod_cast h
    let t : ℚ := 1 / (|w| : ℤ)
    have lo : 0 < t := one_div_pos.mpr (by linarith)
    have hi : t < 1 := (div_lt_one (by linarith)).mpr hh
    have miss (k : ℤ) (eq : (b : ℚ) + t * w = k) : False := by
      have reading := (read t).trans eq
      have hr := rounds t lo hi k reading
      rw [← reading, C.preserves_period_iff _ _ lo hi, castCurrent_dotProduct] at hr
      have zero : w = 0 := by exact_mod_cast hr
      simp [zero] at h
    rcases le_total 0 w with sign | sign
    · apply miss (b + 1)
      dsimp [t]
      rw [abs_of_nonneg sign]
      have hn : (w : ℚ) ≠ 0 := by rw [abs_of_nonneg sign] at hh; linarith
      simp [hn]
    · apply miss (b - 1)
      dsimp [t]
      rw [abs_of_nonpos sign, Int.cast_neg]
      have hn : (w : ℚ) ≠ 0 := by rw [abs_of_nonpos sign, Int.cast_neg] at hh; linarith
      simp [hn, sub_eq_add_neg]
  · intro small t lo hi k reading
    rw [← reading, C.preserves_period_iff _ _ lo hi, castCurrent_dotProduct]
    rw [read] at reading
    exact_mod_cast small_integer_period lo hi small reading

end SignedCycle

section IntegralRows

variable [Fintype E] [DecidableEq E]

private def fractional (q : E → ℚ) : Finset E :=
  Finset.univ.filter fun e => q e ≠ (⌊q e⌋ : ℚ)

private def RatBrackets (q r : E → ℚ) : Prop :=
  ∀ e, (⌊q e⌋ : ℚ) ≤ r e ∧ r e ≤ (⌈q e⌉ : ℚ)

omit [Fintype E] [DecidableEq E] in
private theorem ratBrackets_trans {q r s : E → ℚ} (hr : RatBrackets q r)
    (hs : RatBrackets r s) : RatBrackets q s := by
  intro e
  have hl := Int.le_floor.mpr (hr e).1
  have hu := Int.ceil_le.mpr (hr e).2
  exact ⟨(Int.cast_le.mpr hl).trans (hs e).1, (hs e).2.trans (Int.cast_le.mpr hu)⟩

/-- A nonzero direction supported on the fractional faces hits an integer endpoint
while staying inside every current bracket. The number of fractional faces drops. -/
private theorem move_to_endpoint (q d : E → ℚ) (nonzero : d ≠ 0)
    (supp : ∀ e, e ∉ fractional q → d e = 0) :
    ∃ t : ℚ, RatBrackets q (q + t • d) ∧ (fractional (q + t • d)).card < (fractional q).card := by
  let active := Finset.univ.filter fun e => d e ≠ 0
  have nonempty : active.Nonempty := by
    by_contra! empty
    apply nonzero
    funext e
    by_contra! h
    have : e ∈ active := by simpa [active] using h
    simp [empty] at this
  let ratio := fun e => if 0 < d e then ((⌈q e⌉ : ℚ) - q e) / d e else (q e - ⌊q e⌋) / (-d e)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image active ratio nonempty
  have dj : d j ≠ 0 := by simpa [active] using hj
  have jfrac : j ∈ fractional q := by by_contra h; exact dj (supp j h)
  have nonneg : 0 ≤ ratio j := by
    dsimp [ratio]
    split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr (Int.le_ceil _)) h.le
    · exact div_nonneg (sub_nonneg.mpr (Int.floor_le _)) (neg_nonneg.mpr (le_of_not_gt h))
  refine ⟨ratio j, ?_, ?_⟩
  · intro e
    change (⌊q e⌋ : ℚ) ≤ q e + ratio j * d e ∧ q e + ratio j * d e ≤ ⌈q e⌉
    rcases lt_trichotomy 0 (d e) with hp | hz | hn
    · have ha : e ∈ active := by simpa [active] using hp.ne'
      have bound := hmin e ha
      simp only [ratio, if_pos hp] at bound
      have h : ratio j * d e ≤ (⌈q e⌉ : ℚ) - q e := (le_div_iff₀ hp).mp bound
      exact ⟨(Int.floor_le _).trans (le_add_of_nonneg_right (mul_nonneg nonneg hp.le)), by linarith⟩
    · rw [← hz, mul_zero, add_zero]
      exact ⟨Int.floor_le _, Int.le_ceil _⟩
    · have ha : e ∈ active := by simpa [active] using hn.ne
      have bound := hmin e ha
      simp only [ratio, if_neg hn.not_gt] at bound
      have h : ratio j * (-d e) ≤ q e - ⌊q e⌋ := (le_div_iff₀ (neg_pos.mpr hn)).mp bound
      exact ⟨by linarith, (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos nonneg hn.le)).trans (Int.le_ceil _)⟩
  · have sub : fractional (q + ratio j • d) ⊆ fractional q := by
      intro e he
      by_contra h
      have hd := supp e h
      exact h (by simpa [fractional, hd] using he)
    have leaves : j ∉ fractional (q + ratio j • d) := by
      have hit : ∃ k : ℤ, q j + ratio j * d j = k := by
        by_cases hp : 0 < d j
        · exact ⟨⌈q j⌉, by simp [ratio, hp, dj]⟩
        · refine ⟨⌊q j⌋, ?_⟩
          simp only [ratio, if_neg hp]
          field_simp [dj]
          ring
      obtain ⟨k, hk⟩ := hit
      simp [fractional, hk]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr ⟨j, jfrac, leaves⟩)

/-- Rational action of an integer matrix of balance and period equations. -/
def rationalRows (M : Matrix V E ℤ) : Matrix V E ℚ := fun v e => (M v e : ℚ)

omit [DecidableEq E] in
private theorem rationalRows_mul_int (M : Matrix V E ℤ) (z : E → ℤ) :
    rationalRows M *ᵥ castCurrent z = castCurrent (M *ᵥ z) := by
  funext v
  simp [rationalRows, castCurrent, mulVec, dotProduct, Int.cast_sum]

/-- Column independence restricted to the indicated face set, expressed in the
original coordinates. -/
def IndependentColumns (M : Matrix V E ℤ) (s : Finset E) : Prop :=
  ∀ d : E → ℚ, (∀ e, e ∉ s → d e = 0) → rationalRows M *ᵥ d = 0 → d = 0

/-- Every integral right-hand side in the rational span of these independent
columns has integral coefficients. This is saturation of their integer lattice. -/
def SaturatedColumns (M : Matrix V E ℤ) (s : Finset E) : Prop :=
  ∀ d : E → ℚ, (∀ e, e ∉ s → d e = 0) →
    (∃ b : V → ℤ, rationalRows M *ᵥ d = castCurrent b) → ∃ z : E → ℤ, d = castCurrent z

/-- An integer row operation recovering the selected columns gives a finite
certificate of saturation by recovering the coefficients from any integral RHS. -/
theorem saturated_of_left_inverse [Fintype V] (M : Matrix V E ℤ) (s : Finset E)
    (L : Matrix E V ℤ) (recovers : ∀ f e, e ∈ s → (L * M) f e = if f = e then 1 else 0) :
    SaturatedColumns M s := by
  rintro q support ⟨b, rhs⟩
  refine ⟨L *ᵥ b, ?_⟩
  have product : rationalRows (L * M) = rationalRows L * rationalRows M := by
    ext f e
    simp [rationalRows, Matrix.mul_apply, Int.cast_sum]
  have applying := congrArg (fun x => rationalRows L *ᵥ x) rhs
  rw [mulVec_mulVec, ← product, rationalRows_mul_int] at applying
  refine Eq.trans ?_ applying
  funext f
  calc
    q f = ∑ e, if f = e then q e else 0 := by simp
    _ = _ := by
      change _ = ∑ e, ((L * M) f e : ℚ) * q e
      apply Finset.sum_congr rfl
      intro e _
      by_cases inside : e ∈ s
      · rw [recovers f e inside]
        split <;> simp
      · simp [support e inside]

/-- Every rational input with integral row values admits a floor/ceiling integer
rounding that preserves those values exactly when each independent column subset
is saturated. Necessity freezes the complement.
For sufficiency, pivot within the brackets until the fractional columns are
independent, and then subtract the integral part of that feasible point. -/
theorem universal_rounding_iff_saturated (M : Matrix V E ℤ) :
    (∀ q : E → ℚ, (∃ b : V → ℤ, rationalRows M *ᵥ q = castCurrent b) →
      ∃ z : E → ℤ, InBrackets q z ∧ rationalRows M *ᵥ castCurrent z = rationalRows M *ᵥ q)
    ↔ ∀ s : Finset E, IndependentColumns M s → SaturatedColumns M s := by
  constructor
  · intro rounds s indep q support rhs
    obtain ⟨z, hb, hm⟩ := rounds q rhs
    have eq := indep (castCurrent z - q) (fun e off => by
      have h := hb e
      rw [support e off, Int.floor_zero, Int.ceil_zero] at h
      simp [castCurrent, support e off, le_antisymm h.2 h.1])
      (by rw [mulVec_sub, hm, sub_self])
    exact ⟨z, (sub_eq_zero.mp eq).symm⟩
  · rintro all q ⟨b, hq⟩
    let feasible (x : E → ℚ) := RatBrackets q x ∧ rationalRows M *ᵥ x = castCurrent b
    have existsSize : ∃ n : ℕ, ∃ x : E → ℚ, feasible x ∧ (fractional x).card = n :=
      ⟨_, q, ⟨fun e => ⟨Int.floor_le _, Int.le_ceil _⟩, hq⟩, rfl⟩
    classical
    obtain ⟨x, hx, count⟩ := Nat.find_spec existsSize
    have minimal (y : E → ℚ) (hy : feasible y) : (fractional x).card ≤ (fractional y).card :=
      count.trans_le (Nat.find_min' existsSize ⟨y, hy, rfl⟩)
    have independent : IndependentColumns M (fractional x) := by
      intro d supp kernel
      by_contra nd
      obtain ⟨t, box, drop⟩ := move_to_endpoint x d nd supp
      exact drop.not_ge (minimal (x + t • d) ⟨ratBrackets_trans hx.1 box, by
        rw [mulVec_add, mulVec_smul, kernel, smul_zero, add_zero, hx.2]⟩)
    let floors : E → ℤ := fun e => ⌊x e⌋
    have fixed (e : E) (off : e ∉ fractional x) : (x - castCurrent floors) e = 0 := by
      have he : x e = (⌊x e⌋ : ℚ) := by simpa [fractional] using off
      exact sub_eq_zero.mpr he
    have rhs : rationalRows M *ᵥ (x - castCurrent floors) = castCurrent (b - M *ᵥ floors) := by
      rw [mulVec_sub, hx.2, rationalRows_mul_int]
      funext v
      exact (Int.cast_sub _ _).symm
    obtain ⟨z, hz⟩ := all (fractional x) independent _ fixed ⟨_, rhs⟩
    have xeq : x = castCurrent (z + floors) := (sub_eq_iff_eq_add.mp hz).trans (castCurrent_add _ _).symm
    refine ⟨z + floors, ?_, by rw [← xeq, hx.2, hq]⟩
    intro e
    have h := hx.1 e
    rw [xeq] at h
    exact ⟨Int.cast_le.mp h.1, Int.cast_le.mp h.2⟩

/-- The extra row indexed by `none` is the physical signed cut. Each original
balance row remains present at `some v`. -/
def withPeriod (D : Matrix V E ℤ) (cut : E → ℤ) : Matrix (Option V) E ℤ
  | none, e => cut e
  | some v, e => D v e

/-- The input requires integral balances and the rational current's actual
integral period. A rounding must retain both values in the original brackets. -/
def RoundsAllPeriods (D : Matrix V E ℤ) (cut : E → ℤ) : Prop :=
  ∀ (q : E → ℚ) (b : V → ℤ) (p : ℤ), rationalRows D *ᵥ q = castCurrent b →
    castCurrent cut ⬝ᵥ q = p → ∃ z, RoundsAt (rationalRows D) (castCurrent cut) q p z

/-- A finite algebraic criterion for a general cell network and one integral
cut. Check the independent column subsets of the joint incidence/cut matrix. -/
theorem all_periods_iff_saturated (D : Matrix V E ℤ) (cut : E → ℤ) :
    RoundsAllPeriods D cut ↔
      ∀ s, IndependentColumns (withPeriod D cut) s → SaturatedColumns (withPeriod D cut) s := by
  rw [← universal_rounding_iff_saturated]
  constructor
  · intro all q rhs
    obtain ⟨b, hb⟩ := rhs
    have hrows : rationalRows D *ᵥ q = castCurrent (fun v => b (some v)) :=
      funext fun v => congrFun hb (some v)
    have hcut : castCurrent cut ⬝ᵥ q = b none := congrFun hb none
    obtain ⟨z, hz⟩ := all q _ _ hrows hcut
    refine ⟨z, hz.bracket, funext fun v => ?_⟩
    cases v with
    | none => exact hz.period.trans hcut.symm
    | some v => exact congrFun hz.balance v
  · intro all q b p hrows hcut
    let rhs : Option V → ℤ := fun v => v.elim p b
    have joint : rationalRows (withPeriod D cut) *ᵥ q = castCurrent rhs := by
      funext v
      cases v with
      | none => exact hcut
      | some v => exact congrFun hrows v
    obtain ⟨z, hz, hm⟩ := all q ⟨rhs, joint⟩
    exact ⟨z, hz, funext (fun v => congrFun hm (some v)), (congrFun hm none).trans hcut⟩

/-- An unrestricted period-preserving rounding guarantee forces the absolute
winding of every registered signed simple cycle to be at most one. -/
theorem all_periods_bound_cycles [DecidableEq V] (D : Matrix V E ℤ) (cut : E → ℤ)
    (all : RoundsAllPeriods D cut) {n : ℕ} (C : SignedCycle (rationalRows D) n) :
    |cut ⬝ᵥ C.unitCurrent| ≤ 1 := by
  apply (C.integer_period_criterion cut 0).mp
  intro t _ _ k hk
  exact all _ 0 k (by simp only [C.segment_balance, castCurrent_zero, mulVec_zero]) hk

end IntegralRows

end Max.CurrentRoundingPeriod

/-- info: 'Max.CurrentRoundingPeriod.SignedCycle.supported_balanced_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.SignedCycle.supported_balanced_iff

/-- info: 'Max.CurrentRoundingPeriod.SignedCycle.balanced_roundings_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.SignedCycle.balanced_roundings_iff

/-- info: 'Max.CurrentRoundingPeriod.SignedCycle.attainable_period_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.SignedCycle.attainable_period_iff

/-- info: 'Max.CurrentRoundingPeriod.SignedCycle.integer_period_criterion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.SignedCycle.integer_period_criterion

/-- info: 'Max.CurrentRoundingPeriod.universal_rounding_iff_saturated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.universal_rounding_iff_saturated

/-- info: 'Max.CurrentRoundingPeriod.saturated_of_left_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.saturated_of_left_inverse

/-- info: 'Max.CurrentRoundingPeriod.all_periods_iff_saturated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.all_periods_iff_saturated

/-- info: 'Max.CurrentRoundingPeriod.all_periods_bound_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CurrentRoundingPeriod.all_periods_bound_cycles
