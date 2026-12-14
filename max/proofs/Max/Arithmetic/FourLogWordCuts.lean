import Max.Arithmetic.FourLogWordBounds
import Max.Arithmetic.FourLogHeightCuts
import Max.Arithmetic.FourLogConstruction

/-! A finite list covering every transition out of the six-minor replay domain. -/

namespace Max.Arithmetic.FourLogWordCuts

open FourLogProjection FourLogMinors FourLogDescent FourLogProducer FourLogSeed
open QuadraticCrossings FourLogHeightCuts FourLogWidth FourLogReplay

set_option autoImplicit false

private def signedCuts (a b c : ℤ) :=
  cuts a b (c + 1 - 2 ^ 127) ++ cuts (-a) (-b) (-c - 2 ^ 127)

private lemma signed_length (a b c : ℤ) : (signedCuts a b c).length ≤ 4 := by
  rw [signedCuts, List.length_append]
  exact Nat.add_le_add (cuts_length ..) (cuts_length ..)

private lemma linear_length (b c : ℤ) : (signedCuts 0 b c).length ≤ 2 := by
  have one (m d : ℤ) : (cuts 0 m d).length ≤ 1 := by
    simp only [cuts, lt_self_iff_false, if_false]
    split_ifs <;> simp
  rw [signedCuts, List.length_append, neg_zero]
  exact Nat.add_le_add (one ..) (one ..)

variable {k j : ℤ}

private lemma signed_inside (a b c : ℤ) (ok : fits (a * k ^ 2 + b * k + c))
    (outside : k ∉ signedCuts a b c) (near : j = k - 1 ∨ j = k + 1) :
    fits (a * j ^ 2 + b * j + c) := by
  simp only [signedCuts, List.mem_append, mem_cuts_iff, neg_mul] at outside
  unfold fits at *
  rcases near with rfl | rfl <;> omega

private lemma linear_inside (m a : ℤ) (ok : fits (k * m + a))
    (outside : k ∉ signedCuts 0 m a) (near : j = k - 1 ∨ j = k + 1) :
    fits (j * m + a) := by
  simpa only [zero_mul, zero_add, mul_comm m] using
    signed_inside 0 m a (by simpa only [zero_mul, zero_add, mul_comm m]) outside near

private def crossCuts (m a n b : ℤ) : List ℤ :=
  signedCuts (m * n) (a * n + m * b) (a * b)

private lemma cross_inside (m a n b : ℤ)
    (ok : fits ((k * m + a) * (k * n + b)))
    (outside : k ∉ crossCuts m a n b) (near : j = k - 1 ∨ j = k + 1) :
    fits ((j * m + a) * (j * n + b)) := by
  have eq (i : ℤ) : (i * m + a) * (i * n + b) =
      m * n * i ^ 2 + (a * n + m * b) * i + a * b := by ring
  rw [eq] at ok ⊢
  exact signed_inside _ _ _ ok outside near

private def others (i : Fin 4) : List (Fin 4) :=
  (List.finRange 4).filter (· != i)

/-- The two columns and both exponents vary along the same integer line.
The original Bézout family has both exponent steps zero. -/
structure Motion where
  line : Family
  dx : ℤ
  dy : ℤ

def Motion.eval (f : Motion) (k : ℤ) : Terms :=
  { f.line.eval k with x := k * f.dx + f.line.x, y := k * f.dy + f.line.y }

private def Motion.rowCuts (w : Motion) (i : Fin 4) : List ℤ :=
  let f := w.line
  signedCuts 0 (f.u i) (f.a i) ++ signedCuts 0 (f.v i) (f.b i) ++
    crossCuts w.dx f.x (f.u i) (f.a i) ++ crossCuts w.dy f.y (f.v i) (f.b i) ++
    (others i).flatMap fun r => crossCuts (f.u i) (f.a i) (f.v r) (f.b r)

private theorem Motion.row_length (w : Motion) (i : Fin 4) {n : ℕ}
    (bound : ∀ d, d = w.dx ∨ d = w.dy → ∀ x u a, (crossCuts d x u a).length ≤ n) :
    (w.rowCuts i).length ≤ 4 + n + n + 12 := by
  have count : (others i).length = 3 := by fin_cases i <;> decide
  have h := flatMap_length (others i)
    (fun r => crossCuts (w.line.u i) (w.line.a i) (w.line.v r) (w.line.b r))
    (n := 4) (fun _ => signed_length ..)
  rw [count] at h
  simp only [rowCuts, List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (linear_length ..) (linear_length ..)) (bound _ (.inl rfl) ..)) (bound _ (.inr rfl) ..)) h

/-- Column and height limits, reconstruction, and all twelve off-diagonal
products. Exponent storage is handled separately. -/
private def Motion.columnCuts (w : Motion) (h : Fin 4 → ℕ) : List ℤ :=
  heightCuts h w.line.u w.line.a (2 ^ 128 - 1) ++
    heightCuts h w.line.v w.line.b (2 ^ 128 - 1) ++ (List.finRange 4).flatMap w.rowCuts

def edges (h : Fin 4 → ℕ) (f : Family) : List ℤ := (Motion.mk f 0 0).columnCuts h

theorem edges_length (h : Fin 4 → ℕ) (f : Family) : (edges h f).length ≤ 112 := by
  have row (i : Fin 4) : ((Motion.mk f 0 0).rowCuts i).length ≤ 20 := by
    apply Motion.row_length _ _ (n := 2)
    intro d hd x u a
    obtain rfl | rfl := hd <;> simp [crossCuts, linear_length]
  simp only [edges, Motion.columnCuts, List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (heightCuts_length ..) (heightCuts_length ..))
    (flatMap_length _ _ row)

def Motion.edges (w : Motion) (h : Fin 4 → ℕ) : List ℤ :=
  signedCuts 0 w.dx w.line.x ++ signedCuts 0 w.dy w.line.y ++ w.columnCuts h

theorem Motion.edges_length (w : Motion) (h : Fin 4 → ℕ) : (w.edges h).length ≤ 132 := by
  have row (i : Fin 4) : (w.rowCuts i).length ≤ 24 :=
    Motion.row_length _ _ (n := 4) (fun _ _ _ _ _ => signed_length ..)
  simp only [Motion.edges, columnCuts, List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (linear_length ..) (linear_length ..))
    (Nat.add_le_add (Nat.add_le_add (heightCuts_length ..) (heightCuts_length ..))
      (flatMap_length _ _ row))

private lemma Motion.row_inside {h : Fin 4 → ℕ} {w : Motion}
    (ok : Ready h (w.eval k)) (i : Fin 4)
    (outside : k ∉ w.rowCuts i) (near : j = k - 1 ∨ j = k + 1) :
    fits ((w.eval j).u i) ∧ fits ((w.eval j).v i) ∧
    fits ((w.eval j).x * (w.eval j).u i) ∧ fits ((w.eval j).y * (w.eval j).v i) ∧
    ∀ r, i ≠ r → fits ((w.eval j).u i * (w.eval j).v r) := by
  simp only [rowCuts, List.mem_append, not_or] at outside
  obtain ⟨⟨⟨⟨hu, hv⟩, hx⟩, hy⟩, hc⟩ := outside
  have ou := ok.store.u i
  have ov := ok.store.v i
  have ox := ok.safe.left i
  have oy := ok.safe.right i
  have oc := ok.safe.cross i
  simp only [Motion.eval, Family.eval, combine, one_mul] at ou ov ox oy oc ⊢
  refine ⟨linear_inside _ _ ou hu near, linear_inside _ _ ov hv near,
    cross_inside _ _ _ _ ox hx near, cross_inside _ _ _ _ oy hy near, ?_⟩
  intro r ne
  apply cross_inside _ _ _ _ (oc r ne) _ near
  exact fun hm => hc (List.mem_flatMap.mpr ⟨r, by simp [others, ne.symm], hm⟩)

/-- Ordered minors do not depend on the shift for a Bézout family. -/
def Fixed (f : Family) : Prop :=
  ∀ k i j, minor (f.eval k).u (f.eval k).v i j = minor (f.eval 0).u (f.eval 0).v i j

theorem family_fixed {p q c : Vector4} (s : Seed p q c) (x y : ℤ) : Fixed (s.family x y) := by
  intro k i j
  simp only [Seed.family, Family.eval, minor, combine]
  ring

theorem fixed_order {f : Family} (hf : Fixed f) (k : ℤ) :
    Ordered (f.eval k) ↔ Ordered (f.eval 0) := by
  simp only [Ordered, hf k]

private lemma Motion.inside {h : Fin 4 → ℕ} {w : Motion} (hf : Fixed w.line)
    (ok : Ready h (w.eval k)) (outside : k ∉ w.columnCuts h) (near : j = k - 1 ∨ j = k + 1)
    (hx : fits (w.eval j).x) (hy : fits (w.eval j).y) : Ready h (w.eval j) := by
  simp only [columnCuts, List.mem_append, not_or] at outside
  obtain ⟨⟨ha, hb⟩, hc⟩ := outside
  have r (i : Fin 4) := Motion.row_inside ok i
    (fun hm => hc (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hm⟩)) near
  refine ⟨⟨hx, hy, fun i => (r i).1, fun i => (r i).2.1⟩,
    ⟨?_, ?_, fun i => (r i).2.2.1, fun i => (r i).2.2.2.1, fun i => (r i).2.2.2.2,
    (fixed_order hf j).mpr ((fixed_order hf k).mp ok.safe.det)⟩⟩
  · exact Nat.lt_succ_of_le
      (height_inside h w.line.u w.line.a _ (Nat.le_of_lt_succ ok.safe.first) ha near)
  · exact Nat.lt_succ_of_le
      (height_inside h w.line.v w.line.b _ (Nat.le_of_lt_succ ok.safe.second) hb near)

theorem Motion.ready_inside {h : Fin 4 → ℕ} {w : Motion} (hf : Fixed w.line)
    (ok : Ready h (w.eval k)) (outside : k ∉ w.edges h) (near : j = k - 1 ∨ j = k + 1) :
    Ready h (w.eval j) := by
  simp only [Motion.edges, List.mem_append, not_or] at outside
  exact Motion.inside hf ok outside.2 near
    (linear_inside _ _ ok.store.x outside.1.1 near)
    (linear_inside _ _ ok.store.y outside.1.2 near)

theorem ready_inside {h : Fin 4 → ℕ} {f : Family} (hf : Fixed f)
    (ok : Ready h (f.eval k)) (outside : k ∉ edges h f) (near : j = k - 1 ∨ j = k + 1) :
    Ready h (f.eval j) := by
  have eq (i) : (Motion.mk f 0 0).eval i = f.eval i := by simp [Motion.eval, Family.eval]
  rw [← eq]
  exact Motion.inside (w := ⟨f, 0, 0⟩) hf (by rwa [eq]) outside near
    (by rw [eq]; exact ok.store.x) (by rw [eq]; exact ok.store.y)

end Max.Arithmetic.FourLogWordCuts
