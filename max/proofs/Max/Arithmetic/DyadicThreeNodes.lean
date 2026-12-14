import Max.Arithmetic.DyadicDepth
import Max.Arithmetic.DyadicEvaluation
import Mathlib.RingTheory.Int.Basic

/-!. Three-node determinants with K = 1 and their coefficient obstruction. -/

namespace Max.Arithmetic.DyadicThreeNodes

open InterpolationJetRank DyadicEvaluation DyadicExchange

set_option autoImplicit false

abbrev Tuple := Fin 3 → Point

def InBox (p : Tuple) : Prop :=
  Function.Injective p ∧ ∀ i, (p i).1 < 3 ∧ (p i).2.1 < 1 ∧ (p i).2.2 < 3

def horizontal : Tuple := ![(0, 0, 0), (1, 0, 0), (2, 0, 0)]
def vertical : Tuple := ![(0, 0, 0), (0, 0, 1), (0, 0, 2)]

def nodes (i : Fin 3) := row (K := 1) (L := 3) 0 0 i ⟨by decide, i.isLt⟩

def triple : Fin 3 → Point := ![(0, 0, 0), (1, 0, 0), (0, 0, 1)]

theorem triple_det (g U : ℤ) :
    (sample g U nodes triple).det = (g - 1) * (U - 1) * (U - g) := by
  rw [Matrix.det_fin_three]
  simp [sample, entry, nodes, row, triple]
  ring

theorem complete : Function.Bijective nodes := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor <;> decide +kernel

theorem witnesses : InBox horizontal ∧ InBox vertical ∧ InBox triple := by
  unfold InBox
  decide +kernel

def ordinate {R : Type*} [CommRing R] (g U : R) (q : Point) := g ^ q.1 * U ^ q.2.2

def product {R : Type*} [CommRing R] (g U : R) (p : Tuple) :=
  let w := fun i => ordinate g U (p i)
  (w 1 - w 0) * (w 2 - w 0) * (w 2 - w 1)

theorem determinant (g U : ℤ) (p : Tuple) : (sample g U nodes p).det = product g U p := by
  rw [Matrix.det_fin_three]
  simp [sample, entry, nodes, row, product, ordinate]
  ring

variable {s : ℕ} {g U : ℤ}

private lemma lower_of_dvd {a : ℤ} {k : ℕ} (h : (2 : ℤ) ^ k ∣ a) : (k : ℕ∞) ≤ depth a := by
  rwa [depth_eq, ← pow_dvd_iff_le_emultiplicity]

private lemma extra (u v : ℤ) : 2 ∣ u * v * (v - u) := by
  rcases show 2 ∣ u ∨ 2 ∣ v ∨ 2 ∣ v - u by omega with h | h | h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  · exact dvd_mul_of_dvd_right h _

/-- Extract the common scale from three differences. Two of the three
scaled ordinates agree in parity, including when columns coincide. -/
theorem universal (hg : g ≡ 1 [ZMOD 2 ^ s]) (hu : U ≡ 1 [ZMOD 2 ^ s]) (p : Tuple) :
    ((3 * s + 1 : ℕ) : ℕ∞) ≤ depth (sample g U nodes p).det := by
  rw [determinant]
  apply lower_of_dvd
  let w (i) := ordinate g U (p i)
  have hw (i) : w i ≡ 1 [ZMOD 2 ^ s] := by
    simpa only [w, ordinate, one_pow, one_mul] using (hg.pow (p i).1).mul (hu.pow (p i).2.2)
  obtain ⟨u, h₁⟩ := Int.modEq_iff_dvd.mp ((hw 0).trans (hw 1).symm)
  obtain ⟨v, h₂⟩ := Int.modEq_iff_dvd.mp ((hw 0).trans (hw 2).symm)
  have h₃ : w 2 - w 1 = 2 ^ s * (v - u) := by linear_combination h₂ - h₁
  obtain ⟨k, hk⟩ := extra u v
  refine ⟨k, ?_⟩
  change (w 1 - w 0) * (w 2 - w 0) * (w 2 - w 1) = _
  rw [h₁, h₂, h₃, pow_succ, Nat.mul_comm 3 s, pow_mul]
  linear_combination ((2 : ℤ) ^ s) ^ 3 * hk

theorem horizontal_det (g U : ℤ) :
    (sample g U nodes horizontal).det = g * (g + 1) * (g - 1) ^ 3 := by
  simp [determinant, product, ordinate, horizontal]
  ring

theorem vertical_det (g U : ℤ) :
    (sample g U nodes vertical).det = U * (U + 1) * (U - 1) ^ 3 := by
  simp [determinant, product, ordinate, vertical]
  ring

lemma powers (hs : 2 ≤ s) (hg : depth (g - 1) = s) :
    depth (g * (g + 1) * (g - 1) ^ 3) = ((3 * s + 1 : ℕ) : ℕ∞) := by
  obtain ⟨a, ha, he⟩ := (depth_iff _ _).mp hg
  obtain ⟨b, hb⟩ := (pow_dvd_pow (2 : ℤ) hs).trans (show (2 : ℤ) ^ s ∣ g - 1 from ⟨a, he⟩)
  have h₁ : Odd g := ⟨2 * b, by omega⟩
  have h₂ : g + 1 = 2 * (2 * b + 1) := by omega
  apply (depth_iff _ _).mpr
  refine ⟨g * (2 * b + 1) * a ^ 3, (h₁.mul ⟨b, rfl⟩).mul ha.pow, ?_⟩
  rw [h₂, he, mul_pow, pow_succ (2 : ℤ) (3 * s), Nat.mul_comm 3 s, pow_mul]
  ring

/-- One unit of exact depth supplies an attaining arithmetic progression
of exponents in the original generating box. -/
theorem sharp (hs : 2 ≤ s) (hg : g ≡ 1 [ZMOD 2 ^ s]) (hu : U ≡ 1 [ZMOD 2 ^ s])
    (hit : depth (g - 1) = s ∨ depth (U - 1) = s) :
    (∀ p : Tuple, ((3 * s + 1 : ℕ) : ℕ∞) ≤ depth (sample g U nodes p).det) ∧
    ∃ p : Tuple, InBox p ∧ depth (sample g U nodes p).det = ((3 * s + 1 : ℕ) : ℕ∞) := by
  refine ⟨universal hg hu, ?_⟩
  rcases hit with h | h
  · exact ⟨horizontal, witnesses.1, by rw [horizontal_det, powers hs h]⟩
  · exact ⟨vertical, witnesses.2.1, by rw [vertical_det, powers hs h]⟩

-- The horizontal determinant pays for the cross term in F(xy).
-- The mixed determinant supplies F(U), so divisibility passes to every ordinate.
private lemma two_tests {k : ℕ} (hs : 1 ≤ s) (hg : depth (g - 1) = s)
    (hu : U ≡ 1 [ZMOD 2 ^ s]) (h₁ : (2 : ℤ) ^ k ∣ (sample g U nodes horizontal).det)
    (h₂ : (2 : ℤ) ^ k ∣ (sample g U nodes triple).det) (p : Tuple) :
    (2 : ℤ) ^ k ∣ (sample g U nodes p).det := by
  let m := (2 : ℤ) ^ s
  let d := (2 : ℤ) ^ k
  let F (x : ℤ) := m * (x - 1) * (x - g)
  let good (x : ℤ) := m ∣ x - 1 ∧ d ∣ F x
  obtain ⟨a, ha, he⟩ := (depth_iff _ _).mp hg
  have gm : m ∣ g - 1 := ⟨a, he⟩
  have go : Odd g := by
    have h := (pow_dvd_pow (2 : ℤ) hs).trans gm
    rw [Int.odd_iff]
    omega
  have scale : d ∣ (g + 1) * m ^ 3 := by
    apply (Int.isCoprime_two_left.mpr (go.mul (ha.pow (n := 3)))).pow_left.dvd_of_dvd_mul_left
    rw [horizontal_det, he] at h₁
    convert h₁ using 1 <;> try rfl
    unfold m
    ring
  have G : good g := ⟨gm, by simp [F]⟩
  have H : good U := by
    refine ⟨Int.modEq_iff_dvd.mp hu.symm, ?_⟩
    apply (Int.isCoprime_two_left.mpr ha).pow_left.dvd_of_dvd_mul_left
    rw [triple_det, he] at h₂
    convert h₂ using 1 <;> try rfl
    unfold F m
    ring
  have mul {x y : ℤ} (hx : good x) (hy : good y) : good (x * y) := by
    constructor
    · rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hx.1 y) hy.1
    obtain ⟨a, hax⟩ := hx.1
    obtain ⟨b, hby⟩ := hy.1
    have eq : F (x * y) = F x + x ^ 2 * F y + x * m * (g + 1) * (x - 1) * (y - 1) := by
      unfold F
      ring
    rw [eq, hax, hby]
    refine dvd_add (dvd_add hx.2 (dvd_mul_of_dvd_right hy.2 _)) ?_
    rw [show x * m * (g + 1) * (m * a) * (m * b) = (g + 1) * m ^ 3 * (x * a * b) by ring]
    exact dvd_mul_of_dvd_left scale _
  have power {x : ℤ} (hx : good x) (n : ℕ) : good (x ^ n) := by
    induction n with
    | zero => simp [good, F]
    | succ n ih => rw [pow_succ]; exact mul ih hx
  let w (i) := ordinate g U (p i)
  have hw (i) : good (w i) := mul (power G _) (power H _)
  have term (i j r) : d ∣ (w i - w j) * (w r - 1) * (w r - g) := by
    have gap := dvd_sub (hw i).1 (hw j).1
    rw [sub_sub_sub_cancel_right] at gap
    obtain ⟨b, hb⟩ := gap
    rw [hb, show m * b * (w r - 1) * (w r - g) = F (w r) * b by unfold F; ring]
    exact dvd_mul_of_dvd_left (hw r).2 _
  rw [determinant]
  convert dvd_add (dvd_add (term 1 0 2) (term 0 2 1)) (term 2 1 0) using 1 <;> try rfl
  unfold product w
  ring

/-- If the slope realizes the common depth, the horizontal and mixed
tuples suffice. The bound 3s + 1 can be strict at depth one. -/
theorem minimum (hs : 1 ≤ s) (hg : depth (g - 1) = s) (hu : U ≡ 1 [ZMOD 2 ^ s])
    (p : Tuple) :
    min (depth (sample g U nodes horizontal).det) (depth (sample g U nodes triple).det) ≤
      depth (sample g U nodes p).det := by
  rcases le_total (depth (sample g U nodes horizontal).det)
      (depth (sample g U nodes triple).det) with h | h
  · rw [min_eq_left h]
    exact depth_le_iff.mpr fun k hk => two_tests hs hg hu hk (depth_le_iff.mp h k hk) p
  · rw [min_eq_right h]
    exact depth_le_iff.mpr fun k hk => two_tests hs hg hu (depth_le_iff.mp h k hk) hk p

theorem shallow_exception :
    depth (3 - 1) = 1 ∧ (∀ p : Tuple, 5 ≤ depth (sample 3 3 nodes p).det) ∧
      depth (sample 3 3 nodes horizontal).det = 5 := by
  have h : depth (3 - 1) = 1 := by decide +kernel
  have e : depth (sample 3 3 nodes horizontal).det = 5 := by rw [horizontal_det]; decide +kernel
  refine ⟨h, fun p => ?_, e⟩
  refine le_trans ?_ (minimum (s := 1) (by decide) h (by decide) p)
  rw [e, triple_det]
  decide +kernel

/-- When either generator realizes the common depth, the two axes and
the mixed tuple contain a global minimum, even at depth one. -/
theorem three_witnesses (hs : 1 ≤ s) (hg : g ≡ 1 [ZMOD 2 ^ s]) (hu : U ≡ 1 [ZMOD 2 ^ s])
    (hit : depth (g - 1) = s ∨ depth (U - 1) = s) (p : Tuple) :
    min (min (depth (sample g U nodes horizontal).det) (depth (sample g U nodes vertical).det))
        (depth (sample g U nodes triple).det) ≤ depth (sample g U nodes p).det := by
  rcases hit with h | h
  · exact (min_le_min (min_le_left _ _) le_rfl).trans (minimum hs h hu p)
  let q : Tuple := fun i => ((p i).2.2, (p i).2.1, (p i).1)
  have eq : (sample U g nodes q).det = (sample g U nodes p).det := by
    simp [determinant, product, ordinate, q, mul_comm]
  have rev : depth (sample U g nodes triple).det = depth (sample g U nodes triple).det := by
    rw [triple_det, triple_det, show (U - 1) * (g - 1) * (g - U) =
      -((g - 1) * (U - 1) * (U - g)) by ring]
    simp [depth]
  have hv := minimum hs h hg q
  rw [horizontal_det, rev, eq] at hv
  rw [vertical_det]
  exact (min_le_min (min_le_right _ _) le_rfl).trans hv

/-- The same three points work at every perturbation depth at least three. -/
theorem nine (hu : U ≡ 1 [ZMOD 8]) :
    (∀ p : Tuple, 10 ≤ depth (sample 9 U nodes p).det) ∧
    (sample 9 U nodes horizontal).det = 46080 ∧ depth (sample 9 U nodes horizontal).det = 10 := by
  refine ⟨universal (s := 3) (by decide) hu, ?_⟩
  rw [horizontal_det]
  decide +kernel

/-- The mixed tuple has two terms of depth nine. The sum and every
other determinant have depth at least ten. -/
theorem obstruction (hu : depth (U - 1) = 3) :
    (sample 9 U nodes triple).det = 8 * (U - 1) ^ 2 - 64 * (U - 1) ∧
    depth (8 * (U - 1) ^ 2) = 9 ∧ depth (-(64 * (U - 1))) = 9 ∧
    (∀ p : Tuple, 10 ≤ depth (sample 9 U nodes p).det) ∧
    depth (sample 9 U nodes horizontal).det = 10 := by
  obtain ⟨a, ha, e⟩ := (depth_iff _ 3).mp hu
  have h : U ≡ 1 [ZMOD 8] := (Int.modEq_iff_dvd.mpr (show 8 ∣ U - 1 from ⟨a, e⟩)).symm
  refine ⟨?_, ?_, ?_, (nine h).1, (nine h).2.2⟩
  · rw [triple_det]
    ring
  · exact (depth_iff _ 9).mpr ⟨a ^ 2, ha.pow, by rw [e]; ring⟩
  · exact (depth_iff _ 9).mpr ⟨-a, ha.neg, by rw [e]; ring⟩

theorem mixed_depths :
    depth (25 - 1) = 3 ∧ depth (41 - 1) = 3 ∧
    depth (sample 9 25 nodes triple).det = 10 ∧ depth (sample 9 41 nodes triple).det = 11 ∧
    depth (sample 9 25 nodes horizontal).det = 10 ∧
    depth (sample 9 41 nodes horizontal).det = 10 := by
  rw [triple_det, triple_det, horizontal_det, horizontal_det]
  decide +kernel

open Polynomial

/-- Substitution U = 1 + 8X weights the degree-j coefficient by 8^j. -/
noncomputable def weighted (p : Tuple) : ℤ[X] := product (C 9) (1 + C 8 * X) p

theorem eval_weighted (p : Tuple) (a : ℤ) :
    (weighted p).eval a = (sample 9 (1 + 8 * a) nodes p).det := by
  simp only [determinant, weighted, product, ordinate, eval_sub, eval_add, eval_mul,
    eval_pow, eval_one, eval_C, eval_X]

private lemma ordinate_dvd {R : Type*} [CommRing R] {m a b : R}
    (ha : m ∣ a - 1) (hb : m ∣ b - 1) (p : Point) : m ∣ ordinate a b p - 1 := by
  have ax : m ∣ a ^ p.1 - 1 := by
    simpa only [one_pow] using ha.trans (sub_dvd_pow_sub_pow a 1 p.1)
  have bz : m ∣ b ^ p.2.2 - 1 := by
    simpa only [one_pow] using hb.trans (sub_dvd_pow_sub_pow b 1 p.2.2)
  rw [show ordinate a b p - 1 = (a ^ p.1 - 1) * b ^ p.2.2 + (b ^ p.2.2 - 1) by
    unfold ordinate; ring]
  exact dvd_add (dvd_mul_of_dvd_left ax _) bz

/-- All coefficient depths are at least nine. The two nonzero
coefficients of the mixed tuple both attain nine. -/
theorem envelope :
    (∀ (p : Tuple) (j : ℕ), 9 ≤ depth ((weighted p).coeff j)) ∧
    weighted triple = C 512 * (X ^ 2 - X) ∧
    depth ((weighted triple).coeff 1) = 9 ∧ depth ((weighted triple).coeff 2) = 9 := by
  have mixed : weighted triple = C 512 * (X ^ 2 - X) := by
    simp [weighted, product, ordinate, triple]
    ring
  refine ⟨?_, mixed, ?_, ?_⟩
  · intro p j
    apply lower_of_dvd (k := 9)
    apply (C_dvd_iff_dvd_coeff _ _).mp _ j
    have h₁ : (C 8 : ℤ[X]) ∣ C 9 - 1 := by
      simpa only [map_sub, map_one] using
        map_dvd (C : ℤ →+* ℤ[X]) (show (8 : ℤ) ∣ 9 - 1 by decide)
    have h₂ : (C 8 : ℤ[X]) ∣ 1 + C 8 * X - 1 := by
      rw [add_sub_cancel_left]
      exact dvd_mul_right _ _
    let w (i) := ordinate (C 9 : ℤ[X]) (1 + C 8 * X) (p i)
    have gap (i j) : C 8 ∣ w i - w j := by
      simpa only [sub_sub_sub_cancel_right] using
        dvd_sub (ordinate_dvd h₁ h₂ (p i)) (ordinate_dvd h₁ h₂ (p j))
    rw [show C ((2 : ℤ) ^ 9) = C 8 * C 8 * C 8 by rw [← map_mul, ← map_mul]; rfl]
    exact mul_dvd_mul (mul_dvd_mul (gap 1 0) (gap 2 0)) (gap 2 1)
  all_goals
    rw [mixed, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_X]
    decide +kernel

end Max.Arithmetic.DyadicThreeNodes
