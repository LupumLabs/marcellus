import Max.Arithmetic.FourLogSeed
import Max.Arithmetic.FourLogPinned
import Max.Arithmetic.FourLogExponentScan

/-!
. Exact height-product minimization with two bounded nonzero exponents.

In coordinates relative to the seed, solve x u + y v = (1,0). After a
possible swap the determinant is one, so the second row is (-y,x).
All Bézout solutions in the first row form one integer line.
-/

namespace Max.Arithmetic.FourLogSeed

open FourLogProjection FourLogDescent FourLogProducer FourLogPinned FourLogExponentScan

set_option autoImplicit false

variable {p q c : Vector4} (s : Seed p q c) (h : Fin 4 → ℕ)

/-- One affine line of bases with fixed relation coordinates. -/
structure Family where
  a : Vector4
  b : Vector4
  u : Vector4
  v : Vector4
  x : ℤ
  y : ℤ

def Family.eval (f : Family) (k : ℤ) : Terms :=
  ⟨combine f.u f.a k 1, combine f.v f.b k 1, f.x, f.y⟩

def Seed.family (x y : ℤ) : Family :=
  ⟨combine c s.mate (Int.gcdA x y) (-y), combine c s.mate (Int.gcdB x y) x,
   fun i => y * c i, fun i => -x * c i, x, y⟩

/-- The minimum for a fixed coprime pair and positive orientation. The scan
also visits the transposed pair, covering the other orientation. -/
def Seed.forPair (x y : ℤ) : Terms :=
  let f := s.family x y
  f.eval (bestShift h f.a f.b f.u f.v)

private lemma Seed.columns (x y k : ℤ) :
    ((s.family x y).eval k).u = combine c s.mate (Int.gcdA x y + y * k) (-y) ∧
    ((s.family x y).eval k).v = combine c s.mate (Int.gcdB x y - x * k) x := by
  constructor <;> funext i <;> simp only [family, Family.eval, combine] <;> ring

private lemma bezout {x y : ℤ} (hg : Int.gcd x y = 1) :
    x * Int.gcdA x y + y * Int.gcdB x y = 1 := by
  rw [← Int.gcd_eq_gcd_ab, hg, Nat.cast_one]

theorem Seed.family_spec {E : ℕ} {x y : ℤ} (he : Eligible E x y) (k : ℤ) :
    Candidate p q c ((s.family x y).eval k) ∧
    max ((s.family x y).eval k).x.natAbs ((s.family x y).eval k).y.natAbs ≤ E := by
  obtain ⟨hx, hy, hb, hg⟩ := he
  have ex : x * (Int.gcdA x y + y * k) + y * (Int.gcdB x y - x * k) = 1 := by
    exact Eq.trans (by ring) (bezout hg)
  obtain ⟨hu, hv⟩ := s.columns x y k
  refine ⟨s.candidate hu hv ?_ hx hy ex ?_, hb⟩
  · rw [mul_comm _ x, neg_mul, sub_neg_eq_add, ex]
    rfl
  · change x * -y + y * x = 0
    ring

theorem Seed.forPair_spec {E : ℕ} {x y : ℤ} (he : Eligible E x y) :
    Candidate p q c (s.forPair h x y) ∧
    max (s.forPair h x y).x.natAbs (s.forPair h x y).y.natAbs ≤ E :=
  s.family_spec he _

-- The parameter is recovered exactly, even when the candidate uses a
-- different Bézout solution from the one returned by the extended gcd.
private lemma Seed.oriented {x y a b d e : ℤ} (hg : Int.gcd x y = 1)
    (det : a * e - b * d = 1) (ex : x * a + y * d = 1) (ey : x * b + y * e = 0) :
    ∃ k, ((s.family x y).eval k).u = combine c s.mate a b ∧
      ((s.family x y).eval k).v = combine c s.mate d e := by
  have hb : b = -y := by
    calc
      b = b * (x * a + y * d) - a * (x * b + y * e) := by rw [ex, ey]; ring
      _ = -y * (a * e - b * d) := by ring
      _ = -y := by rw [det, mul_one]
  have he : e = x := by
    calc
      e = e * (x * a + y * d) - d * (x * b + y * e) := by rw [ex, ey]; ring
      _ = x * (a * e - b * d) := by ring
      _ = x := by rw [det, mul_one]
  let r := Int.gcdA x y
  let t := Int.gcdB x y
  let k := a * t - d * r
  have hr : x * r + y * t = 1 := bezout hg
  have ha : r + y * k = a := by
    calc
      _ = a * (x * r + y * t) + r * (1 - (x * a + y * d)) := by unfold k; ring
      _ = a := by rw [hr, ex]; ring
  have hd : t - x * k = d := by
    calc
      _ = d * (x * r + y * t) + t * (1 - (x * a + y * d)) := by unfold k; ring
      _ = d := by rw [hr, ex]; ring
  obtain ⟨hu, hv⟩ := s.columns x y k
  refine ⟨k, ?_⟩
  rw [hu, hv, ha, hd, hb, he]
  exact ⟨rfl, rfl⟩

/-- Recover the exact ordered columns. Swapping preserves cost, but a
checked signed minor may fit in only one orientation. -/
theorem Seed.realizes {E : ℕ} {t : Terms} (ht : Candidate p q c t)
    (hb : max t.x.natAbs t.y.natAbs ≤ E) :
    ∃ x y k, Eligible E x y ∧
      (t = (s.family x y).eval k ∨ t = ((s.family x y).eval k).swap) := by
  obtain ⟨a, b, d, e, hu, hv, hd, ex, ey⟩ := s.parameters ht
  rcases show a * e - b * d = 1 ∨ a * e - b * d = -1 by omega with det | det
  · obtain ⟨k, h₁, h₂⟩ := s.oriented ht.coprime det ex ey
    refine ⟨t.x, t.y, k, ⟨ht.first, ht.second, hb, ht.coprime⟩, .inl ?_⟩
    exact congrArg₂ (fun u v => Terms.mk u v t.x t.y) (hu.trans h₁.symm) (hv.trans h₂.symm)
  · have hg := (Int.gcd_comm t.y t.x).trans ht.coprime
    have rev : d * b - e * a = 1 := by linarith only [det]
    obtain ⟨k, h₁, h₂⟩ := s.oriented hg rev ((add_comm _ _).trans ex) ((add_comm _ _).trans ey)
    refine ⟨t.y, t.x, k, ⟨ht.second, ht.first, (max_comm _ _).le.trans hb, hg⟩, .inr ?_⟩
    exact congrArg₂ (fun u v => Terms.mk u v t.x t.y) (hu.trans h₂.symm) (hv.trans h₁.symm)

theorem swap_product (t : Terms) : t.swap.product h = t.product h := mul_comm _ _

theorem Seed.covers {E : ℕ} {t : Terms} (ht : Candidate p q c t)
    (hb : max t.x.natAbs t.y.natAbs ≤ E) :
    ∃ x y, Eligible E x y ∧ (s.forPair h x y).product h ≤ t.product h := by
  obtain ⟨x, y, k, he, ht⟩ := s.realizes ht hb
  have hm : (s.forPair h x y).product h ≤ ((s.family x y).eval k).product h :=
    bestShift_min h _ _ _ _ k
  refine ⟨x, y, he, ?_⟩
  rcases ht with rfl | rfl
  · exact hm
  · rw [swap_product]
    exact hm

/-- Mathematical feasibility. This makes no word-size assumption. -/
def Fits (p q c : Vector4) (E : ℕ) (t : Terms) : Prop :=
  Candidate p q c t ∧ max t.x.natAbs t.y.natAbs ≤ E

structure Optimum (p q c : Vector4) (h : Fin 4 → ℕ) (E : ℕ) (t : Terms) : Prop where
  fits : Fits p q c E t
  minimum : ∀ u, Fits p q c E u → t.product h ≤ u.product h

theorem Seed.scan_optimal {E : ℕ} {t : Terms} (hs : scan h (s.forPair h) E = some t) :
    Optimum p q c h E t := by
  have hm := scan_spec h (s.forPair h) E
  rw [hs] at hm
  obtain ⟨⟨x, y, he, rfl⟩, hmin⟩ := hm
  refine ⟨s.forPair_spec h he, fun u hu => ?_⟩
  obtain ⟨a, b, ha, hab⟩ := s.covers h hu.1 hu.2
  exact (hmin a b ha).trans hab

inductive Outcome
  | found (terms : Terms)
  | infeasible
  | limit

def Feasible (p q c : Vector4) (h : Fin 4 → ℕ) (E J : ℕ) : Prop :=
  ∃ t, Fits p q c E t ∧ t.product h ≤ J

/-- Try the unrestricted optimum before paying for the quadratic scan.
The limit counts signed pairs, including noncoprime ones. -/
def Seed.search (E J pairLimit : ℕ) : Outcome :=
  if E = 0 then .infeasible
  else
    let t := s.minimum h
    if J < t.product h then .infeasible
    else if max t.x.natAbs t.y.natAbs ≤ E then .found t
    else if 4 * E ^ 2 ≤ pairLimit then
      match scan h (s.forPair h) E with
      | none => .infeasible
      | some u => if u.product h ≤ J then .found u else .infeasible
    else .limit

theorem Seed.search_spec (E J pairLimit : ℕ) :
    match s.search h E J pairLimit with
    | .found t => Optimum p q c h E t ∧ t.product h ≤ J
    | .infeasible => ¬ Feasible p q c h E J
    | .limit => pairLimit < 4 * E ^ 2 ∧
        E < max (s.minimum h).x.natAbs (s.minimum h).y.natAbs := by
  unfold search
  by_cases hz : E = 0
  · rw [if_pos hz]
    rintro ⟨t, ⟨ht, hb⟩, _⟩
    have hx := ht.first
    omega
  rw [if_neg hz]
  dsimp only
  obtain ⟨ht, hmin⟩ := s.minimum_spec h
  by_cases over : J < (s.minimum h).product h
  · rw [if_pos over]
    rintro ⟨t, ⟨hc, _⟩, hj⟩
    exact over.not_ge ((hmin t hc).trans hj)
  rw [if_neg over]
  by_cases fit : max (s.minimum h).x.natAbs (s.minimum h).y.natAbs ≤ E
  · rw [if_pos fit]
    exact ⟨⟨⟨ht, fit⟩, fun u hu => hmin u hu.1⟩, le_of_not_gt over⟩
  rw [if_neg fit]
  by_cases ok : 4 * E ^ 2 ≤ pairLimit
  · rw [if_pos ok]
    cases hs : scan h (s.forPair h) E with
    | none => exact absurd ((scan_eq_none_iff _ _ _).mp hs) hz
    | some t =>
      have opt := s.scan_optimal h hs
      dsimp only
      by_cases budget : t.product h ≤ J
      · rw [if_pos budget]
        exact ⟨opt, budget⟩
      · rw [if_neg budget]
        rintro ⟨u, hu, hj⟩
        exact budget ((opt.minimum u hu).trans hj)
  · rw [if_neg ok]
    exact ⟨lt_of_not_ge ok, lt_of_not_ge fit⟩

/-- With positive weights, the relation norm is a sufficient cap for
skipping enumeration. For tighter caps an explicit scan budget suffices. -/
theorem Seed.search_iff {E J pairLimit : ℕ}
    (enough : 4 * E ^ 2 ≤ pairLimit ∨
      ((∀ i, 0 < h i) ∧ FourLogReduction.supNorm c ≤ E)) :
    (∃ t, s.search h E J pairLimit = .found t) ↔ Feasible p q c h E J := by
  have hs := s.search_spec h E J pairLimit
  cases he : s.search h E J pairLimit with
  | found t =>
    rw [he] at hs
    exact iff_of_true ⟨t, rfl⟩ ⟨t, hs.1.fits, hs.2⟩
  | infeasible =>
    rw [he] at hs
    exact iff_of_false (by simp) hs
  | limit =>
    rw [he] at hs
    obtain ⟨hh, he⟩ := enough.resolve_left hs.1.not_ge
    exact absurd ((s.exponent_bound h hh).trans he) hs.2.not_ge

theorem Seed.search_minimum {E J : ℕ} (pairLimit : ℕ) (hh : ∀ i, 0 < h i)
    (he : FourLogReduction.supNorm c ≤ E) (hj : (s.minimum h).product h ≤ J) :
    s.search h E J pairLimit = .found (s.minimum h) := by
  have bound := (s.exponent_bound h hh).trans he
  have hx := (s.minimum_spec h).1.first
  have pos : E ≠ 0 := by omega
  simp [search, pos, not_lt_of_ge hj, bound]

-- An index-six presentation. The two exponents in the saturated basis
-- are -2 and 3. The original generators cannot produce this relation.
#guard
  let p : Vector4 := ![4, 6, 0, 0]
  let q : Vector4 := ![2, 3, 6, 9]
  let c : Vector4 := ![-4, -6, 6, 9]
  let h : Fin 4 → ℕ := ![2, 3, 5, 7]
  match prepare p q c with
  | .error _ => false
  | .ok s =>
    match s.search h 3 403 0, s.search h 3 402 0, s.search h 0 403 0 with
    | .found t, .infeasible, .infeasible => t.product h == 403
    | _, _, _ => false

-- The cheap basis violates E=1. A complete scan raises the optimum
-- from one to n. A shorter scan cannot certify infeasibility.
#guard
  let n : ℕ := 10 ^ 45
  let p : Vector4 := ![1, 0, 0, 0]
  let q : Vector4 := ![0, 1, 0, 0]
  let h : Fin 4 → ℕ := fun _ => 1
  match prepare p q ![1, n, 0, 0] with
  | .error _ => false
  | .ok s =>
    match s.search h n 1 0, s.search h 1 n 3, s.search h 1 (n - 1) 4, s.search h 1 n 4 with
    | .found a, .limit, .infeasible, .found b =>
      a.product h == 1 && b.product h == n && b.x.natAbs == 1 && b.y.natAbs == 1
    | _, _, _, _ => false

end Max.Arithmetic.FourLogSeed
