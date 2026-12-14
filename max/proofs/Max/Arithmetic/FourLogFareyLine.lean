import Max.Arithmetic.FourLogFareyLift

/-!. Bound a whole affine Farey line by cutting its denominators and
the exact replay constraints. The root paths need no run endpoints. -/

namespace Max.Arithmetic.Farey

open FourLogProjection FourLogDescent FourLogMinors FourLogProducer FourLogSeed
open FourLogReplay FourLogWordCuts FourLogPinned QuadraticCrossings

set_option autoImplicit false

variable {c m : Vector4} {h : Fin 4 → ℕ} {E : ℕ} {l : Line} {r : Lift} {k j : ℤ}

/-- The determinant identity reconstructs the same relation on both orders
and all four sign choices. No primitivity assumption is needed here. -/
theorem Node.relation {n : Node} (hn : n.Adj) (c m : Vector4) (r : Lift) :
    (n.terms c m r).relation = c := by
  funext i
  have eq : -n.e * (n.a * c i + n.b * m i) + n.b * (n.d * c i + n.e * m i) = c i := by
    calc
      _ = (n.b * n.d - n.a * n.e) * c i := by ring
      _ = c i := by rw [hn.2.2, one_mul]
  rcases r with ⟨u, v, s⟩
  cases u <;> cases v <;> cases s <;>
    simp [terms, Terms.swap, Terms.relation, combine, Lift.sign] <;> linarith only [eq]

/-- Capping the two positive denominators caps both signed exponents. -/
def Node.Bounded (n : Node) (E : ℕ) : Prop :=
  (0 < n.b ∧ n.b ≤ E) ∧ (0 < n.e ∧ n.e ≤ E)

instance (n : Node) (E : ℕ) : Decidable (n.Bounded E) := by
  unfold Node.Bounded
  infer_instance

theorem Node.bounded_iff {n : Node} (hn : n.Adj) (c m : Vector4) (r : Lift) :
    n.Bounded E ↔ max (n.terms c m r).x.natAbs (n.terms c m r).y.natAbs ≤ E := by
  obtain ⟨hb, he, _⟩ := hn
  have one (b) : (Lift.sign b).natAbs = 1 := by cases b <;> rfl
  unfold terms
  split <;> simp only [Bounded, Terms.swap, Int.natAbs_mul, one, one_mul, Int.natAbs_neg] <;>
    omega

/-- Return the whole record to keep the compiler from delaying the four
reads until each coordinate lookup. -/
@[noinline] def materialize (t : Terms) : Terms :=
  {t with u := packed (t.u 0) (t.u 1) (t.u 2) (t.u 3),
          v := packed (t.v 0) (t.v 1) (t.v 2) (t.v 3)}

theorem materialize_eq (t : Terms) : materialize t = t := by simp [materialize, packed_eq]

def Line.motion (l : Line) (c m : Vector4) (r : Lift) : Motion :=
  let a := materialize (l.base.terms c m r)
  let u := materialize (l.step.terms c m r)
  ⟨⟨a.u, a.v, u.u, u.v, a.x, a.y⟩, u.x, u.y⟩

theorem Line.eval_motion (l : Line) (c m : Vector4) (r : Lift) (k : ℤ) :
    (l.motion c m r).eval k = (l.eval k).terms c m r := by
  simp only [motion, materialize_eq, Motion.eval, Family.eval, Node.terms, eval]
  split <;> simp only [Terms.swap, Terms.mk.injEq]
  all_goals refine ⟨?_, ?_, by ring, by ring⟩ <;> funext i <;> simp only [combine] <;> ring

theorem Line.fixed (hl : l.Unimodular) (c m : Vector4) (r : Lift) :
    Fixed (l.motion c m r).line := by
  intro k i j
  let f := l.motion c m r
  change minor (f.eval k).u (f.eval k).v i j = minor (f.eval 0).u (f.eval 0).v i j
  simp only [f, eval_motion, Node.minor_terms, hl k, hl 0]

private def band (E : ℕ) (a b : ℤ) := cuts 0 (-b) (1 - a) ++ cuts 0 b (a - E)

private lemma band_length (E : ℕ) (a b : ℤ) : (band E a b).length ≤ 2 := by
  simp only [band, cuts, lt_self_iff_false, if_false]
  split_ifs <;> simp

private lemma band_inside {a b : ℤ}
    (ok : 0 < a + k * b ∧ a + k * b ≤ E) (out : k ∉ band E a b)
    (near : j = k - 1 ∨ j = k + 1) : 0 < a + j * b ∧ a + j * b ≤ E := by
  simp only [band, List.mem_append, mem_cuts_iff, zero_mul, zero_add, neg_mul, mul_comm b] at out
  rcases near with rfl | rfl <;> omega

def Line.capCuts (l : Line) (E : ℕ) : List ℤ :=
  band E l.base.b l.step.b ++ band E l.base.e l.step.e

theorem Line.capCuts_length (l : Line) (E : ℕ) : (l.capCuts E).length ≤ 4 := by
  rw [capCuts, List.length_append]
  exact Nat.add_le_add (band_length ..) (band_length ..)

theorem Line.bounded_inside (ok : (l.eval k).Bounded E) (out : k ∉ l.capCuts E)
    (near : j = k - 1 ∨ j = k + 1) : (l.eval j).Bounded E := by
  rw [capCuts, List.mem_append, not_or] at out
  exact ⟨band_inside ok.1 out.1 near, band_inside ok.2 out.2 near⟩

end Max.Arithmetic.Farey
