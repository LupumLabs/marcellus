import Max.Arithmetic.DyadicBoundaryGraph

/-!. Integral row operations for the quadratic graph. -/

namespace Max.Arithmetic.DyadicBoundary

open DyadicBlock

set_option autoImplicit false

variable {I : Type*} {n : ℕ}

private lemma raise (x i : ℕ) :
    (x : ℤ) * binom x i = i * binom x i + (i + 1 : ℤ) * binom x (i + 1) := by
  by_cases hi : i ≤ x
  · have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq x i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one] at h
    unfold binom
    linear_combination -h
  · simp [binom, Nat.choose_eq_zero_of_lt (show x < i by omega),
      Nat.choose_eq_zero_of_lt (show x < i + 1 by omega)]

/-- Multiplication by the graph polynomial raises the order at most twice. -/
def shift (v : ℕ → I → ℤ) (i : ℕ) : I → ℤ :=
  ((i : ℤ)*(40*i-39)) • v i + ((i+1 : ℤ)*(80*i+1)) • v (i+1) +
    (40*(i+1 : ℤ)*(i+2)) • v (i+2)

def base (x : I → ℕ) (i : ℕ) : I → ℤ := fun j => binom (x j) i

def first (x z : I → ℕ) (i : ℕ) : I → ℤ := fun j => 256 * z j * binom (x j) i

def second (x z : I → ℕ) (i : ℕ) : I → ℤ :=
  fun j => 131072 * binom (z j) 2 * binom (x j) i

private lemma shift_base (x : I → ℕ) (i : ℕ) (j : I) :
    shift (base x) i j = curve (x j) * binom (x j) i := by
  have h := raise (x j) (i+1)
  rw [Nat.cast_add, Nat.cast_one] at h
  simp only [shift, base, Pi.add_apply, Pi.smul_apply, smul_eq_mul, curve]
  linear_combination (39-40*(x j : ℤ)-40*i) * raise (x j) i - 40*(i+1 : ℤ) * h

private lemma double (z : ℕ) : 2 * binom z 2 = (z : ℤ) * (z - 1) := by
  have h := raise z 1
  simp only [show binom z 1 = (z : ℤ) by simp [binom], Nat.cast_one] at h
  linear_combination -h

def high (n : ℕ) (v : ℕ → I → ℤ) (i : ℕ) : I → ℤ :=
  if i < n then 0 else v i

def low (n : ℕ) (v : ℕ → I → ℤ) (i : ℕ) : I → ℤ :=
  if i < n then v i else 0

def linear (n : ℕ) (x z : I → ℕ) (i : ℕ) : I → ℤ :=
  first x z i + shift (high n (base x)) i

/-- Remove the lower linear orders from every quadratic row, in addition
to clearing the lower constant orders. All coefficients are integral. -/
def square (n : ℕ) (x z : I → ℕ) (i : ℕ) : I → ℤ :=
  second x z i - (256 : ℤ) • shift (high n (base x)) i +
    shift (fun a => (2 : ℤ) • high n (linear n x z) a - shift (high n (base x)) a) i

private lemma shift_sub (v w : ℕ → I → ℤ) (i : ℕ) :
    shift v i - shift w i = shift (fun a => v a - w a) i := by
  funext j
  simp only [shift, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma shift_mem (S : Submodule ℤ (I → ℤ)) (v : ℕ → I → ℤ)
    (hv : ∀ i, v i ∈ S) (i : ℕ) : shift v i ∈ S :=
  S.add_mem (S.add_mem (S.smul_mem _ (hv _)) (S.smul_mem _ (hv _))) (S.smul_mem _ (hv _))

private lemma cut (v : ℕ → I → ℤ) (i : ℕ) :
    v i - high n v i = low n v i := by
  unfold high low
  split <;> simp

private lemma raw_square (x z : I → ℕ) (i : ℕ) :
    (fun j => binom (x j) i * graph (x j) (z j) ^ 2) =
    second x z i + (256 : ℤ) • first x z i +
      shift (fun a => (2 : ℤ) • first x z a + shift (base x) a) i := by
  funext j
  have h := shift_base x i j
  simp only [shift, base, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, graph, second, first]
  rw [shift]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, first, shift_base]
  linear_combination -(512*(z j : ℤ) + curve (x j)) * h - 65536 * binom (x j) i * double (z j)

/-- Passing to the cleaned rows preserves the entire integral row module. -/
theorem clean_rows (S : Submodule ℤ (I → ℤ)) (n : ℕ) (x z : I → ℕ) :
    (∀ i : Index n,
      (fun j => binom (x j) i.1.val * graph (x j) (z j) ^ i.2.val) ∈ S) ↔
    (∀ i < n, base x i ∈ S) ∧ (∀ i < n, linear n x z i ∈ S) ∧
      (∀ i < n, square n x z i ∈ S) := by
  let A := shift (base x)
  let B := shift (high n (base x))
  let L := linear n x z
  let Y := fun i => first x z i + A i
  let Z := fun i j => binom (x j) i * graph (x j) (z j) ^ 2
  have y (i) : (fun j => binom (x j) i * graph (x j) (z j) ^ 1) = Y i := by
    funext j
    simp only [Y, A, Pi.add_apply, shift_base, first, graph, pow_one]
    ring
  have raw : (∀ i : Index n,
      (fun j => binom (x j) i.1.val * graph (x j) (z j) ^ i.2.val) ∈ S) ↔
      (∀ i < n, base x i ∈ S) ∧ (∀ i < n, Y i ∈ S) ∧ (∀ i < n, Z i ∈ S) := by
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => h (⟨i, hi⟩, 2)⟩
      · simpa using! h (⟨i, hi⟩, 0)
      · rw [← y]; exact h (⟨i, hi⟩, 1)
    · rintro ⟨h, h₁, h₂⟩ ⟨i, l⟩
      fin_cases l
      · simpa using! h i i.isLt
      · exact (y i).symm ▸ h₁ i i.isLt
      · exact h₂ i i.isLt
  rw [raw]
  apply and_congr_right
  intro hb
  have ab (i) : A i - B i ∈ S := by
    rw [show A i - B i = shift (low n (base x)) i by
      simp only [A, B, shift_sub, cut]]
    apply shift_mem
    intro a
    unfold low
    split
    · exact hb _ ‹_›
    · exact S.zero_mem
  have yl (i) : Y i ∈ S ↔ L i ∈ S := by
    rw [← S.sub_mem_iff_left (ab i), show Y i - (A i - B i) = L i by
      unfold Y A L linear B
      abel]
  simp only [yl]
  apply and_congr_right
  intro hl
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  let V := fun a => (2 : ℤ) • first x z a + A a
  let W := fun a => (2 : ℤ) • high n L a - B a
  have diff : shift V i - shift W i ∈ S := by
    rw [shift_sub]
    apply shift_mem
    intro a
    have ha : low n L a ∈ S := by
      unfold low
      split
      · exact hl _ ‹_›
      · exact S.zero_mem
    have e : V a - W a = (2 : ℤ) • low n L a + (A a - B a) := by
      rw [← cut]
      funext j
      simp only [V, W, L, linear, B, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact S.add_mem (S.smul_mem _ ha) (ab _)
  rw [← S.sub_mem_iff_left (S.smul_mem (256 : ℤ) (hl i ‹_›)), ← S.sub_mem_iff_left diff]
  suffices Z i - (256 : ℤ) • L i - (shift V i - shift W i) = square n x z i by rw [this]
  unfold Z
  rw [raw_square]
  change second x z i + (256 : ℤ) • first x z i + shift V i -
    (256 : ℤ) • (first x z i + B i) - (shift V i - shift W i) =
      second x z i - (256 : ℤ) • B i + shift W i
  rw [smul_add]
  abel

end Max.Arithmetic.DyadicBoundary
