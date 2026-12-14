import Max.Arithmetic.DyadicBlock
import Max.Arithmetic.DyadicNormalizedMinor

/-! Replay a complete block in any certified row order. -/

namespace Max.Arithmetic.DyadicBlock

open DyadicEvaluation DyadicExchange InterpolationJetRank Matrix

set_option autoImplicit false

variable {n N k t : ℕ} [NeZero n] {g U : ℤ}

/-- A block is the part of the evaluation family with free exponent zero. -/
def asRow (r : Index n) : Row n 3 := ⟨0, r⟩

def sampleAt (g U : ℤ) (order : Fin N → Index n) (x z : Fin N → ℕ) : Square N :=
  Matrix.of fun i j => entry g U (x j) 0 (z j) (asRow (order i))

theorem ordered_iff {order : Fin N → Index n} (ho : Function.Bijective order) :
    Bound n (unit g U) k ↔ ∀ x z, (2 : ℤ) ^ k ∣ (sampleAt g U order x z).det := by
  let e := Equiv.ofBijective order ho
  let M (x z : Index n → ℕ) := Matrix.of fun i j : Index n =>
    (x j : ℤ) ^ i.1.val * unit g U (x j) (z j) ^ i.2.val
  have eq (x z : Index n → ℕ) :
      (M x z).det = (sampleAt g U order (x ∘ e) (z ∘ e)).det := by
    rw [← det_submatrix_equiv_self e]
    simp only [sampleAt, entry, asRow, Fin.val_zero, pow_zero, mul_one]
    rfl
  constructor
  · intro h x z
    have hd : (2 : ℤ) ^ k ∣ (M (x ∘ e.symm) (z ∘ e.symm)).det := h _ _
    simpa [eq, Function.comp_assoc] using hd
  · intro h x z
    change (2 : ℤ) ^ k ∣ (M x z).det
    rw [eq]
    exact h _ _

/-- The lower bound and the attaining minor must use the same ordered rows. -/
theorem sharp_iff {order : Fin N → Index n} (ho : Function.Bijective order)
    {a b : Fin N → ℕ} (hit : depth (sampleAt g U order a b).det = t)
    (lower : ∀ x z, (2 : ℤ) ^ t ∣ (sampleAt g U order x z).det) :
    Bound n (unit g U) k ↔ k ≤ t := by
  rw [ordered_iff ho]
  constructor
  · intro h
    have hd := h a b
    rwa [pow_dvd_iff_le_emultiplicity, ← depth_eq, hit, ENat.coe_le_coe] at hd
  · exact fun hk x z => (pow_dvd_pow _ hk).trans (lower x z)

/-- A rectangular test at y = 0 covers every natural block column. -/
theorem box_bound (g U : ℤ) (order : Fin N → Index n) (H : Square N) (e : Fin N → ℕ)
    (hh : Odd H.det) (hb : ∀ i (x : Fin (n * 3)) (z : Fin 3),
      (2 : ℤ) ^ e i ∣ ∑ r, H i r * entry g U x 0 z (asRow (order r))) (x z : Fin N → ℕ) :
    (2 : ℤ) ^ (∑ i, e i) ∣ (sampleAt g U order x z).det := by
  apply pow_dvd_det_of_box g U (asRow ∘ order) H e hh _ x (fun _ => 0) z
  intro i a b c
  simpa only [Function.comp_apply, asRow, entry, Fin.val_zero, pow_zero] using hb i a c

end Max.Arithmetic.DyadicBlock
