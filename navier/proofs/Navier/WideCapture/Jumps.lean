import Navier.WideCapture.FromSum
import Navier.ExactSumCapture.FaceTerms

/-! Wall rises and squared differences before the physical rate factors. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture.Worker (Entry negated negated_spec score batch batch_spec)

structure Jump where
  u : U64
  v : U64
  left : exponent u < 2047
  right : exponent v < 2047

def Jump.delta (j : Jump) : ℝ := realValue j.v - realValue j.u

namespace Row

inductive Form where
  | rise
  | squares

def term : Form → Jump → ℝ
  | .rise, j => j.delta
  | .squares, j => j.delta^2

def exact (form : Form) (xs : List Jump) : ℝ := (xs.map (term form)).sum

/-- ExactSum::add_pair skips either sign of zero. -/
def pair (a b : U64) : List Entry :=
  if magnitude a = 0 ∨ magnitude b = 0 then [] else [.pair a b .Full]

private theorem pair_spec (a b : U64) (ha : exponent a < 2047) (hb : exponent b < 2047) :
    Worker.Finite (pair a b) ∧ (pair a b).length ≤ 1 ∧ score (pair a b) = realValue a * realValue b := by
  have vanish : ∀ w, magnitude w = 0 → realValue w = 0 := by
    intro w hz
    rw [Navier.ExactRoundCapture.value_eq, hz]
    simp [signedBy]
  unfold pair
  split
  next h =>
    rcases h with za | zb
    · simp [Worker.Finite, score, vanish a za]
    · simp [Worker.Finite, score, vanish b zb]
  next =>
    simp [Worker.Finite, Entry.finite, Contribution.finite, ha, hb, score, Entry.real,
      Contribution.real, discount]

def entries : Form → Jump → List Entry
  | .rise, j => [.word j.v, .word (negated j.u)]
  | .squares, j =>
    let cross := pair (negated j.u) j.v
    pair j.u j.u ++ pair j.v j.v ++ cross ++ cross

private theorem append (xs ys : List Entry) :
    Worker.Finite (xs ++ ys) ↔ Worker.Finite xs ∧ Worker.Finite ys := by
  simp only [Worker.Finite, List.mem_append, or_imp, forall_and]

private theorem add (xs ys : List Entry) : score (xs ++ ys) = score xs + score ys := by
  simp [score]

private theorem entry_spec (form : Form) (j : Jump) :
    Worker.Finite (entries form j) ∧ (entries form j).length ≤ 4 ∧
      score (entries form j) = term form j := by
  have hn : exponent (negated j.u) < 2047 := by rw [(negated_spec _).1]; exact j.left
  cases form with
  | rise =>
    simp [entries, Worker.Finite, Entry.finite, hn, j.right, score, Entry.real, term, Jump.delta,
      (negated_spec j.u).2, sub_eq_add_neg]
  | squares =>
    obtain ⟨ua, ul, us⟩ := pair_spec j.u j.u j.left j.left
    obtain ⟨va, vl, vs⟩ := pair_spec j.v j.v j.right j.right
    obtain ⟨xa, xl, cross⟩ := pair_spec (negated j.u) j.v hn j.right
    simp only [entries, append, ua, va, xa, and_self, List.length_append, add, us, vs, cross,
      (negated_spec j.u).2, term, Jump.delta, true_and]
    exact ⟨by omega, by ring⟩

private theorem expand (form : Form) (xs : List Jump) :
    let es := xs.flatMap (entries form)
    Worker.Finite es ∧ es.length ≤ 4 * xs.length ∧ score es = exact form xs := by
  induction xs with
  | nil => simp [Worker.Finite, score, exact]
  | cons j tail ih =>
    obtain ⟨head, size, value⟩ := entry_spec form j
    obtain ⟨rest, length, eq⟩ := ih
    simp only [List.flatMap_cons, append, head, rest, and_self, true_and, List.length_append,
      List.length_cons, add, value, eq]
    exact ⟨by omega, by simp [exact]⟩

/-- The signed and expanded-square paths use the same captured
finite insertions and single extended conversion. -/
def reduce (form : Form) (xs : List Jump) (buf : Storage) : Result (U64 × I32) := do
  let acc ← (batch (xs.flatMap (entries form))).run
  fromSum acc buf

theorem reduce_spec (form : Form) (xs : List Jump) (buf : Storage) (count : xs.length ≤ 2^60) :
    reduce form xs buf ⦃ p => Rounded (exact form xs) p ⦄ := by
  obtain ⟨finite, size, eq⟩ := expand form xs
  obtain ⟨acc, run, valid, _, amount, _⟩ := batch_spec _ finite (by omega)
  rw [reduce, run, bind_tc_ok, ← eq, ← amount]
  exact from_sum acc buf valid

end Row

/-- info: 'Navier.WideCapture.Row.reduce_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Row.reduce_spec

end
end Navier.WideCapture
