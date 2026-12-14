import Navier.HomPolyCapture.Meaning.Hall
import Navier.Analysis.HallRadius442

/-!
# Strict block comparison for the two-degree Hall witness

A row needs two independent determinant tests. Each block uses one
dyadic scale for all three entries. The unsigned lower bounds also
certify the signs of both diagonal entries on success.
-/

namespace Navier.HomPolyCapture.Meaning.Hall

open Aeneas Aeneas.Std NavierHomPolyCapture
open Navier.HomPolyCapture.Soundness (mag4Val)
open Navier.HomPolyCapture.StreamingAndGateRefinement (check_u512_product_lt_shifted_sound)
open Navier.Analysis.Hall.Radius

set_option autoImplicit false
noncomputable section

structure Block where
  bits : U32
  first : Word
  second : Word
  cross : Word

namespace Block

variable (p : Block) {a b r : ℝ}

def Accepted : Prop :=
  hom_poly.kernel.check_u512_product_lt_shifted p.cross p.cross 0#u32
    p.first p.second 0#u32 true = Result.ok hom_poly.kernel.HomStatus.Ok

def value (x : Word) : ℝ := (mag4Val x : ℝ) / 2 ^ p.bits.val

def Encloses (a b r : ℝ) : Prop :=
  p.value p.first ≤ a ∧ p.value p.second ≤ b ∧ |r| ≤ p.value p.cross

theorem positive (ok : p.Accepted) (bound : p.Encloses a b r) :
    0 < a ∧ 0 < a * b - r ^ 2 := by
  have cmp := check_u512_product_lt_shifted_sound _ _ _ _ _ _ true ok
  simp only [if_true, show (0#u32).val = 0 from rfl, pow_zero, mul_one] at cmp
  have lt : p.value p.cross * p.value p.cross < p.value p.first * p.value p.second := by
    unfold value
    rw [div_mul_div_comm, div_mul_div_comm]
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    exact_mod_cast cmp
  have nn (x : Word) : 0 ≤ p.value x := by unfold value; positivity
  obtain ⟨ca, cb, cr⟩ := bound
  have pos := pos_of_mul_pos_left ((mul_self_nonneg _).trans_lt lt) (nn _)
  refine ⟨pos.trans_le ca, sub_pos.mpr ?_⟩
  rw [← sq_abs, sq]
  exact (mul_self_le_mul_self (abs_nonneg _) cr).trans_lt
    (lt.trans_le (mul_le_mul ca cb (nn _) (pos.le.trans ca)))

theorem boundary_rejected (bound : p.Encloses a b r)
    (bad : a ≤ 0 ∨ a * b ≤ r ^ 2) : ¬ p.Accepted := by
  intro ok
  obtain ⟨pos, det⟩ := p.positive ok bound
  exact bad.elim pos.not_ge (sub_pos.mp det).not_ge

end Block

structure Mode where
  outer : Block
  inner : Block

namespace Mode

variable (p : Mode)

def Accepted : Prop := p.outer.Accepted ∧ p.inner.Accepted

/-- The common polynomial evaluations and the four entry bounds are
separate obligations from the captured multiplications. -/
def Encloses (l s g q b : ℝ) : Prop :=
  let c := q / (4 * l * s)
  let u := g / (2 * l * s ^ 2)
  let z := u - (q + b) / (8 * l)
  let f := -b / (4 * l * s)
  p.outer.Encloses (a14 g q u) (b14 b f) (r14 s q b u f) ∧
  p.inner.Encloses (a23 q z) (b23 g b f) (r23 s q b z f) ∧
  |c| ≤ 1 / 20 ∧ |u| ≤ 1 / 20 ∧ |z| ≤ 1 / 20 ∧ |f| ≤ 1 / 20

theorem tests {l s g q b : ℝ} (ok : p.Accepted) (bound : p.Encloses l s g q b) :
    Tests l s g q b := by
  obtain ⟨out, inn, window⟩ := bound
  obtain ⟨a, d⟩ := p.outer.positive ok.1 out
  obtain ⟨e, k⟩ := p.inner.positive ok.2 inn
  exact ⟨a, d, e, k, window⟩

end Mode

/-- The same two polynomials must explain every receipt. -/
theorem certified442 {ι : Type*} [DecidableEq ι] {I S : Finset ι} {s : ι → ℝ}
    {a : ℕ → ℝ} (p : ι → Mode) (hs : ∀ i ∈ I, 0 < s i)
    (inj : Set.InjOn (fun i => s i ^ 2) S) (size : S.card = 222)
    (zero : ∑ k ∈ Finset.range 223, a k = 0) (ok : ∀ i ∈ I, (p i).Accepted)
    (bounds : ∀ i ∈ I,
      let A := (ordinary S (fun j => s j ^ 2)).eval (s i ^ 2)
      let B := (gainSeries 222 a).eval (s i ^ 2)
      (p i).Encloses 720000 (s i) (51 / 100 * A + 49 / 100 * B)
        (5013 / 5000 * A) (1999 / 2000 * A)) :
    Realized I s 720000 221 :=
  radius442 hs inj size zero fun i hi => (p i).tests (ok i hi) (bounds i hi)

end
end Navier.HomPolyCapture.Meaning.Hall

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.Block.positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.Block.positive

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.Block.boundary_rejected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.Block.boundary_rejected

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.Mode.tests' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.Mode.tests

/-- info: 'Navier.HomPolyCapture.Meaning.Hall.certified442' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.HomPolyCapture.Meaning.Hall.certified442
