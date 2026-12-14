import Max.Remeshing.SimplexBernstein
import Mathlib.Tactic.LinearCombination

/-!
# Factor and weighted-squares leaves for simplex Bernstein certificates

Data, `eval`, `InTriangle`, `affine`, `zeroTable`, `certify` and `certifyAffine` are those of
`Max.SimplexBernstein`; `eval P s t` evaluates the rational data `P` at real `(s, t)`. A chart is
the data `e`, `L1`, `L2` of `certifyAffine`: the map `(x, z) ↦ (affine L1 e x z, affine L2 e x z)`
on the closed triangle `InTriangle x z`. Its closed image is the closed chart image, and each
statement below on the chart holds at every point `(affine L1 e x z, affine L2 e x z)` with
`InTriangle x z`, for every integer `e` and forms `L1`, `L2`.

`mulData P Q` is the data of the product, for tables over any commutative ring with decidable
equality (`evalWith_mulData`), and `cleared P` is `clearWith (denLcm P) P`, the integer numerators
of `P` over `denLcm P` (`evalWith_cleared`). The identity checks work on cleared integer data.
`factorId P G Q` is `zeroTable P` when `G` or `Q` has only zero entries, `false` when only `P` has,
and otherwise `true` when every entry of
`denLcm G * denLcm Q • cleared P - denLcm P • mulData (cleared G) (cleared Q)` is zero; when it is
`true`, `P = G Q` at every real point (`eval_eq_of_factorId`). `factorLeaf dG dQ e L1 L2 P G Q m`
tests, in this order and stopping at the first failure, `0 < e`, `Fits dG G`, `Fits dQ Q`,
`factorId P G Q`, `certifyAffine dG e L1 L2 G 0` and `certifyAffine dQ e L1 L2 Q m`, the last two
skipped when every entry of `G` is zero, and is `true` when all pass. Then, for every `dG`, `dQ` and
rational `m`, at every point of the closed chart image `0 ≤ G` and `m G ≤ P` (`factorLeaf_le`), so
`0 ≤ P` there when `0 ≤ m` (`factorLeaf_nonneg`), and `P = 0` at every real point where `G = 0`
(`factorLeaf_eq_zero`). `le_of_factorId` gives `m G ≤ P` at a point of the closed chart image from
`factorId P G Q`, `certifyAffine dQ e L1 L2 Q m` and any proof of `0 ≤ G` at that point, for example
a structural one when `G` is a product of chart coordinates.

`squaresData cs gs` is integer data `T` over a positive denominator `D` of `∑ cᵢ Rᵢ² + ∑ gⱼ Sⱼ²`,
over the pairs `(cᵢ, Rᵢ)` of `cs` and the triples `(dⱼ, gⱼ, Sⱼ)` of `gs` (`represents_squaresData`).
Each term is cleared on its own, and the terms are added by `addFrac` over the least common multiple
of the two denominators, so a denominator shared by many terms is not multiplied, and a table whose
factor is `1` is not rescaled (`scaleBy`). A zero term, with weight `0` or a zero table `R`, `g` or
`S`, is `([], 1)`: it is neither cleared nor squared and leaves the sum and its denominator as they
are. `squaresId P cs gs` is `true` when every entry of `scaleBy (denLcm P) T - D • cleared P` is
zero, and then `P = ∑ cᵢ Rᵢ² + ∑ gⱼ Sⱼ²` at every real point (`eval_eq_of_squaresId`).
`squaresLeaf e L1 L2 P cs gs` tests, in this order and stopping at the first failure, `0 ≤ cᵢ` for
every pair, `0 < e` and `Fits dⱼ gⱼ` for every triple, `squaresId P cs gs`, and
`certifyAffine dⱼ e L1 L2 gⱼ 0` for every triple whose `gⱼ` and `Sⱼ` are not zero tables, and is
`true` when all pass. Then `0 ≤ P` at every point of the closed chart image (`squaresLeaf_nonneg`),
and at every real point when `gs` is empty (`squaresLeaf_nonneg_of_nil`). The check allows zeros of
`P` inside the chart. Both leaves order their tests from cheapest to dearest, sign and shape scans
first, then the identity, then the Bernstein certificates, and `&&` stops at the first failure, so
an input that a scan rejects costs no product of tables. The shape scans `0 < e` and `Fits` repeat
checks made inside `certifyAffine`, so the soundness proofs do not use them, but they are part of
the acceptance rule: they apply to every `G`, `Q` and `gⱼ`, also where a zero table skips the
Bernstein certificate, so adding a zero term whose `gⱼ` fails `Fits dⱼ gⱼ` turns an accepted input
into a rejected one.

Face zeros. For an integer table `T` with nonnegative entries, every `n`, and a point with `0 ≤ x`,
`0 ≤ z`, `0 ≤ y` at which `form n T x z y = 0`, every term `T i j x^i z^j y^(n-i-j)` vanishes
(`term_eq_zero_of_form_eq_zero`), and `form n T` vanishes at every point `(x', z', y')` with
nonnegative coordinates that are zero wherever those of `(x, z, y)` are (`form_eq_zero_of_support`).
Hence, for every `d`, if `certify d P 0 = true` and `P` vanishes at a point `(x, z)` of the closed
triangle, then `entry (homogenize d (clearWith (denLcm P) P)) i j` and `bernsteinAt d P i j` are
zero for every `(i, j)` with `x^i z^j (1 - x - z)^(d-i-j) ≠ 0` (`entry_eq_zero_of_certify`), and `P`
vanishes at every point of the closed triangle whose coordinates `x`, `z`, `1 - x - z` are zero
wherever those of `(x, z)` are, that is on the closed face through `(x, z)`
(`eval_eq_zero_of_certify`). At an interior point this face is the whole closed triangle
(`eval_eq_zero_of_certify_interior`). `eval_affine_eq_zero_of_certifyAffine` and
`eval_affine_eq_zero_of_certifyAffine_interior` are the same for
`certifyAffine d e L1 L2 P 0 = true` on the closed chart image.

Division by `z`. `shiftZ Q` is the data of `z Q`, and for every `n` entry `(i, j + 1)` of
`homogenize n (shiftZ N)` is entry `(i, j)` of `homogenize (n - 1) N` (`entry_homogenize_shiftZ`).
Hence, for every `d`, if `certify d (shiftZ Q) 0 = true`, the face-zero conclusion holds for `Q`: a
zero of `Q` at a point of the closed triangle extends to the closed face through it
(`eval_eq_zero_of_certify_shiftZ`).
-/

namespace Max.SimplexBernsteinLeaves

open Max.SimplexBernstein

set_option autoImplicit false

variable {α : Type*}

/-! ## Products of data -/

section Product

variable [CommRing α] [DecidableEq α]

/-- Data of the product of `∑ r b z^b` and the polynomial `Q`, for every row `r` and table `Q`
(`evalWith_mulRowData`); zero entries of `r` add nothing. -/
def mulRowData (r : List α) (Q : List (List α)) : List (List α) :=
  r.foldr (fun c acc => add (scaled c Q) (shiftZ acc)) []

/-- Data of the product of the polynomials `P` and `Q`, for all tables `P`, `Q`
(`evalWith_mulData`). -/
def mulData (P Q : List (List α)) : List (List α) :=
  P.foldr (fun r acc => add (mulRowData r Q) (shiftX acc)) []

/-- `mulData T T`, with `T` passed once. -/
def squareData (T : List (List α)) : List (List α) := mulData T T

variable (f : α →+* ℝ)

theorem evalWith_mulRowData (r : List α) (Q : List (List α)) (x z : ℝ) :
    evalWith f (mulRowData r Q) x z = rowEval f r z * evalWith f Q x z := by
  induction r with
  | nil => simp [mulRowData, evalWith, rowEval]
  | cons c r ih =>
    simp only [mulRowData, List.foldr_cons] at ih ⊢
    rw [evalWith_add, evalWith_scaled, evalWith_shiftZ, ih, rowEval]
    ring

theorem evalWith_mulData (P Q : List (List α)) (x z : ℝ) :
    evalWith f (mulData P Q) x z = evalWith f P x z * evalWith f Q x z := by
  induction P with
  | nil => simp [mulData, evalWith]
  | cons r P ih =>
    simp only [mulData, List.foldr_cons] at ih ⊢
    rw [evalWith_add, evalWith_mulRowData, evalWith_shiftX, ih, evalWith]
    ring

theorem evalWith_squareData (T : List (List α)) (x z : ℝ) :
    evalWith f (squareData T) x z = evalWith f T x z ^ 2 := by
  rw [squareData, evalWith_mulData, sq]

end Product

/-- The integer numerators `clearWith (denLcm P) P` of `P` over `denLcm P`
(`evalWith_cleared`). -/
def cleared (P : List (List ℚ)) : List (List ℤ) := clearWith (denLcm P) P

theorem evalWith_cleared (P : List (List ℚ)) (s t : ℝ) :
    evalWith (Int.castRingHom ℝ) (cleared P) s t = denLcm P * eval P s t :=
  evalWith_clearWith _ P (dvd_denLcm P) s t

theorem denLcm_pos_real (P : List (List ℚ)) : (0 : ℝ) < denLcm P := by
  exact_mod_cast denLcm_pos P

/-- `k • A`, and `A` itself when `k = 1`, for every `k` and every integer table `A`
(`evalWith_scaleBy`). -/
def scaleBy (k : ℕ) (A : List (List ℤ)) : List (List ℤ) := if k = 1 then A else smul (k : ℤ) A

theorem evalWith_scaleBy (k : ℕ) (A : List (List ℤ)) (s t : ℝ) :
    evalWith (Int.castRingHom ℝ) (scaleBy k A) s t = k * evalWith (Int.castRingHom ℝ) A s t := by
  unfold scaleBy
  split_ifs with h
  · simp [h]
  · simp [evalWith_smul]

theorem eval_eq_zero_of_zeroTable {P : List (List ℚ)} (h : zeroTable P = true) (s t : ℝ) :
    eval P s t = 0 :=
  evalWith_eq_zero_of_zeroTable (Rat.castHom ℝ) P h s t

/-! ## The factor leaf -/

/-- The identity check of the factor leaf, for all tables. If every entry of `G` or of `Q` is
zero, it is `zeroTable P`; otherwise, if every entry of `P` is zero, it is `false`; otherwise it is
`true` exactly when every entry of the integer table `D_G D_Q P' - D_P G' Q'` is zero, where `X'`
is `cleared X` and `D_X` is `denLcm X`, the product `G' Q'` being `mulData`. The first two cases
compute no product; in the third each side is scaled once, by the single product `D_G D_Q`
(skipped when it is `1`) or by `-D_P`. When `true`, `P = G Q` at every real point
(`eval_eq_of_factorId`). -/
def factorId (P G Q : List (List ℚ)) : Bool :=
  if zeroTable G || zeroTable Q then zeroTable P
  else if zeroTable P then false
  else zeroTable (add (scaleBy (denLcm G * denLcm Q) (cleared P))
    (smul (-(denLcm P : ℤ)) (mulData (cleared G) (cleared Q))))

theorem eval_eq_of_factorId {P G Q : List (List ℚ)} (h : factorId P G Q = true) (s t : ℝ) :
    eval P s t = eval G s t * eval Q s t := by
  unfold factorId at h
  split_ifs at h with hz hP0
  · rw [eval_eq_zero_of_zeroTable h]
    rcases Bool.or_eq_true_iff.1 hz with hG | hQ
    · rw [eval_eq_zero_of_zeroTable hG, zero_mul]
    · rw [eval_eq_zero_of_zeroTable hQ, mul_zero]
  have key := evalWith_eq_zero_of_zeroTable (Int.castRingHom ℝ) _ h s t
  simp only [evalWith_add, evalWith_scaleBy, evalWith_smul, evalWith_mulData, evalWith_cleared,
    eq_intCast, Int.cast_neg, Int.cast_natCast, Nat.cast_mul] at key
  have hP := denLcm_pos_real P
  have hG := denLcm_pos_real G
  have hQ := denLcm_pos_real Q
  have : ((denLcm P : ℝ) * denLcm G * denLcm Q) * (eval P s t - eval G s t * eval Q s t) = 0 := by
    linear_combination key
  have ne : (denLcm P : ℝ) * denLcm G * denLcm Q ≠ 0 := by positivity
  linarith [(mul_eq_zero.1 this).resolve_left ne]

/-- From the identity `P = G Q`, the bound `m ≤ Q` on the chart and a proof of `0 ≤ G` at a point
of the closed chart image, `m G ≤ P` at that point. -/
theorem le_of_factorId {dQ : ℕ} {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ} {P G Q : List (List ℚ)} {m : ℚ}
    (hid : factorId P G Q = true) (hQ : certifyAffine dQ e L1 L2 Q m = true) {x z : ℝ}
    (tri : InTriangle x z) (hG : 0 ≤ eval G (affine L1 e x z) (affine L2 e x z)) :
    (m : ℝ) * eval G (affine L1 e x z) (affine L2 e x z) ≤
      eval P (affine L1 e x z) (affine L2 e x z) := by
  rw [eval_eq_of_factorId hid, mul_comm (m : ℝ)]
  exact mul_le_mul_of_nonneg_left (le_eval_affine_of_certify hQ tri) hG

/-- The factor leaf: `true` exactly when `0 < e`, `Fits dG G`, `Fits dQ Q`, `factorId P G Q`,
`zeroTable G || certifyAffine dG e L1 L2 G 0` and `zeroTable G || certifyAffine dQ e L1 L2 Q m` are
all `true`. They are tested in this order and the test stops at the first failure, so the shape
scans reject before the identity is computed and the identity before a Bernstein certificate; the
certificate of `G` is tested before that of `Q`, and neither is computed when every entry of `G`
is zero, since then `P = G Q = 0`. -/
def factorLeaf (dG dQ : ℕ) (e : ℤ) (L1 L2 : ℤ × ℤ × ℤ) (P G Q : List (List ℚ)) (m : ℚ) : Bool :=
  decide (0 < e) && decide (Fits dG G) && decide (Fits dQ Q) && factorId P G Q &&
    (zeroTable G || certifyAffine dG e L1 L2 G 0) && (zeroTable G || certifyAffine dQ e L1 L2 Q m)

/-- Soundness of the factor leaf: `0 ≤ G` and `m G ≤ P` at every point of the closed chart image,
for every `dG`, `dQ` and rational `m`. -/
theorem factorLeaf_le {dG dQ : ℕ} {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ} {P G Q : List (List ℚ)} {m : ℚ}
    (h : factorLeaf dG dQ e L1 L2 P G Q m = true) {x z : ℝ} (tri : InTriangle x z) :
    0 ≤ eval G (affine L1 e x z) (affine L2 e x z) ∧
      (m : ℝ) * eval G (affine L1 e x z) (affine L2 e x z) ≤
        eval P (affine L1 e x z) (affine L2 e x z) := by
  simp only [factorLeaf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hid⟩, hG⟩, hQ⟩ := h
  by_cases hz : zeroTable G = true
  · have g0 := eval_eq_zero_of_zeroTable hz (affine L1 e x z) (affine L2 e x z)
    rw [eval_eq_of_factorId hid, g0]
    simp
  · rw [Bool.not_eq_true] at hz
    simp only [hz, Bool.false_or] at hG hQ
    have g : 0 ≤ eval G (affine L1 e x z) (affine L2 e x z) := by
      simpa using le_eval_affine_of_certify hG tri
    exact ⟨g, le_of_factorId hid hQ tri g⟩

/-- With `0 ≤ m`, the factor leaf gives `0 ≤ P` at every point of the closed chart image. -/
theorem factorLeaf_nonneg {dG dQ : ℕ} {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ} {P G Q : List (List ℚ)} {m : ℚ}
    (h : factorLeaf dG dQ e L1 L2 P G Q m = true) (hm : 0 ≤ m) {x z : ℝ} (tri : InTriangle x z) :
    0 ≤ eval P (affine L1 e x z) (affine L2 e x z) := by
  obtain ⟨g, le⟩ := factorLeaf_le h tri
  have : (0 : ℝ) ≤ m := by exact_mod_cast hm
  exact (mul_nonneg this g).trans le

/-- The restore: `P = 0` at every real point where `G = 0`. -/
theorem factorLeaf_eq_zero {dG dQ : ℕ} {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ} {P G Q : List (List ℚ)} {m : ℚ}
    (h : factorLeaf dG dQ e L1 L2 P G Q m = true) {s t : ℝ} (zero : eval G s t = 0) :
    eval P s t = 0 := by
  simp only [factorLeaf, Bool.and_eq_true] at h
  rw [eval_eq_of_factorId h.1.1.2, zero, zero_mul]

/-! ## The weighted-squares leaf -/

/-- `0 < a.2` and `a.1` evaluates to `a.2` times `v` at every real point. -/
def Represents (a : List (List ℤ) × ℕ) (v : ℝ → ℝ → ℝ) : Prop :=
  0 < a.2 ∧ ∀ s t, evalWith (Int.castRingHom ℝ) a.1 s t = a.2 * v s t

/-- Integer data over a positive denominator for `c R²`, for every pair `(c, R)`
(`represents_constTerm`): `([], 1)` when `c = 0` or every entry of `R` is zero, with no clearing
or squaring; otherwise `c.num` times the square of `cleared R`, over `c.den * (denLcm R)^2`. -/
def constTerm (c : ℚ × List (List ℚ)) : List (List ℤ) × ℕ :=
  if decide (c.1 = 0) || zeroTable c.2 then ([], 1)
  else (smul c.1.num (squareData (cleared c.2)), c.1.den * denLcm c.2 ^ 2)

/-- Integer data over a positive denominator for `g S²`, for every triple `(d, g, S)`; `d` is not
read (`represents_weightTerm`): `([], 1)` when every entry of `g` or every entry of `S` is zero,
with no clearing or product; otherwise `cleared g` times the square of `cleared S`, over
`denLcm g * (denLcm S)^2`. -/
def weightTerm (g : ℕ × List (List ℚ) × List (List ℚ)) : List (List ℤ) × ℕ :=
  if zeroTable g.2.1 || zeroTable g.2.2 then ([], 1)
  else (mulData (cleared g.2.1) (squareData (cleared g.2.2)), denLcm g.2.1 * denLcm g.2.2 ^ 2)

/-- The pair `(scaleBy (L / E) A + scaleBy (L / D) T, L)` with `L = Nat.lcm E D`, for all inputs.
For positive `E` and `D` it is integer data over the positive denominator `L` for
`A / E + T / D` (`represents_addFrac`); if `E = 0` or `D = 0` then `L = 0` and nothing is
claimed. A table is left as it is exactly when its factor `L / E` or `L / D` is `1`, that is,
when its denominator already equals `L`; otherwise every entry of that table is rescaled. -/
def addFrac : List (List ℤ) × ℕ → List (List ℤ) × ℕ → List (List ℤ) × ℕ
  | (A, E), (T, D) =>
    let L := Nat.lcm E D
    (add (scaleBy (L / E) A) (scaleBy (L / D) T), L)

/-- Integer data over a positive denominator for `∑ cᵢ Rᵢ² + ∑ gⱼ Sⱼ²`, over the pairs `(cᵢ, Rᵢ)`
of `cs` and the triples `(dⱼ, gⱼ, Sⱼ)` of `gs`, for all lists (`represents_squaresData`); `([], 1)`
for empty lists. A zero term is `([], 1)` and `addFrac` leaves the sum and its denominator as they
are. A term that repeats an earlier one is cleared and squared again; repeated terms are not
merged. -/
def squaresData (cs : List (ℚ × List (List ℚ)))
    (gs : List (ℕ × List (List ℚ) × List (List ℚ))) : List (List ℤ) × ℕ :=
  gs.foldl (fun acc g => addFrac acc (weightTerm g))
    (cs.foldl (fun acc c => addFrac acc (constTerm c)) ([], 1))

/-- The identity check of the weighted-squares leaf: with `(T, D) = squaresData cs gs`, `true`
exactly when every entry of `scaleBy (denLcm P) T - D • cleared P` is zero; each side is scaled
once, the first not at all when `denLcm P = 1`. Then `P = ∑ cᵢ Rᵢ² + ∑ gⱼ Sⱼ²` at every real point
(`eval_eq_of_squaresId`). -/
def squaresId (P : List (List ℚ)) (cs : List (ℚ × List (List ℚ)))
    (gs : List (ℕ × List (List ℚ) × List (List ℚ))) : Bool :=
  match squaresData cs gs with
  | (T, D) => zeroTable (add (scaleBy (denLcm P) T) (smul (-(D : ℤ)) (cleared P)))

theorem represents_addFrac {a b : List (List ℤ) × ℕ} {va vb : ℝ → ℝ → ℝ}
    (ha : Represents a va) (hb : Represents b vb) :
    Represents (addFrac a b) fun s t => va s t + vb s t := by
  obtain ⟨A, E⟩ := a
  obtain ⟨T, D⟩ := b
  obtain ⟨hE, hA⟩ := ha
  obtain ⟨hD, hT⟩ := hb
  dsimp only at hE hA hD hT
  have e1 : ((Nat.lcm E D / E : ℕ) : ℝ) * E = Nat.lcm E D := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left E D)
  have e2 : ((Nat.lcm E D / D : ℕ) : ℝ) * D = Nat.lcm E D := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right E D)
  refine ⟨Nat.lcm_pos hE hD, fun s t => ?_⟩
  simp only [addFrac, evalWith_add, evalWith_scaleBy, hA, hT]
  linear_combination va s t * e1 + vb s t * e2

theorem represents_constTerm (c : ℚ × List (List ℚ)) :
    Represents (constTerm c) fun s t => (c.1 : ℝ) * eval c.2 s t ^ 2 := by
  unfold constTerm
  split_ifs with hz
  · refine ⟨Nat.one_pos, fun s t => ?_⟩
    rcases Bool.or_eq_true_iff.1 hz with hc | hR
    · simp [evalWith, of_decide_eq_true hc]
    · simp [evalWith, eval_eq_zero_of_zeroTable hR]
  refine ⟨Nat.mul_pos c.1.den_pos (pow_pos (denLcm_pos _) 2), fun s t => ?_⟩
  have den : (c.1.den : ℝ) ≠ 0 := by exact_mod_cast c.1.den_nz
  simp only [evalWith_smul, evalWith_squareData, evalWith_cleared, eq_intCast, Nat.cast_mul,
    Nat.cast_pow, Rat.cast_def]
  field_simp

theorem represents_weightTerm (g : ℕ × List (List ℚ) × List (List ℚ)) :
    Represents (weightTerm g) fun s t => eval g.2.1 s t * eval g.2.2 s t ^ 2 := by
  unfold weightTerm
  split_ifs with hz
  · refine ⟨Nat.one_pos, fun s t => ?_⟩
    rcases Bool.or_eq_true_iff.1 hz with hg | hS
    · simp [evalWith, eval_eq_zero_of_zeroTable hg]
    · simp [evalWith, eval_eq_zero_of_zeroTable hS]
  refine ⟨Nat.mul_pos (denLcm_pos _) (pow_pos (denLcm_pos _) 2), fun s t => ?_⟩
  simp only [evalWith_mulData, evalWith_squareData, evalWith_cleared, Nat.cast_mul, Nat.cast_pow]
  ring

theorem represents_squaresData (cs : List (ℚ × List (List ℚ)))
    (gs : List (ℕ × List (List ℚ) × List (List ℚ))) :
    Represents (squaresData cs gs) fun s t =>
      (cs.map fun c => (c.1 : ℝ) * eval c.2 s t ^ 2).sum +
        (gs.map fun g => eval g.2.1 s t * eval g.2.2 s t ^ 2).sum := by
  have hc : ∀ (cs : List (ℚ × List (List ℚ))) (acc : List (List ℤ) × ℕ) (v : ℝ → ℝ → ℝ),
      Represents acc v → Represents (cs.foldl (fun acc c => addFrac acc (constTerm c)) acc)
        fun s t => v s t + (cs.map fun c => (c.1 : ℝ) * eval c.2 s t ^ 2).sum := by
    intro cs
    induction cs with
    | nil => intro acc v h; simpa using h
    | cons c cs ih =>
      intro acc v h
      have := ih _ _ (represents_addFrac h (represents_constTerm c))
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      convert this using 3
      ring
  have hg : ∀ (gs : List (ℕ × List (List ℚ) × List (List ℚ))) (acc : List (List ℤ) × ℕ)
      (v : ℝ → ℝ → ℝ), Represents acc v →
      Represents (gs.foldl (fun acc g => addFrac acc (weightTerm g)) acc)
        fun s t => v s t + (gs.map fun g => eval g.2.1 s t * eval g.2.2 s t ^ 2).sum := by
    intro gs
    induction gs with
    | nil => intro acc v h; simpa using h
    | cons g gs ih =>
      intro acc v h
      have := ih _ _ (represents_addFrac h (represents_weightTerm g))
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      convert this using 3
      ring
  have start : Represents ([], 1) fun _ _ => 0 := ⟨Nat.one_pos, fun s t => by simp [evalWith]⟩
  have := hg gs _ _ (hc cs _ _ start)
  simpa [squaresData] using this

theorem eval_eq_of_squaresId {P : List (List ℚ)} {cs : List (ℚ × List (List ℚ))}
    {gs : List (ℕ × List (List ℚ) × List (List ℚ))} (h : squaresId P cs gs = true) (s t : ℝ) :
    eval P s t = (cs.map fun c => (c.1 : ℝ) * eval c.2 s t ^ 2).sum +
      (gs.map fun g => eval g.2.1 s t * eval g.2.2 s t ^ 2).sum := by
  have hrep := represents_squaresData cs gs
  unfold squaresId at h
  revert h hrep
  rcases squaresData cs gs with ⟨T, D⟩
  rintro h ⟨hD, hT⟩
  dsimp only at h hD hT
  have key := evalWith_eq_zero_of_zeroTable (Int.castRingHom ℝ) _ h s t
  simp only [evalWith_add, evalWith_scaleBy, evalWith_smul, evalWith_cleared, hT s t, eq_intCast,
    Int.cast_neg, Int.cast_natCast] at key
  have hP := denLcm_pos_real P
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have : ((denLcm P : ℝ) * D) * (eval P s t - ((cs.map fun c => (c.1 : ℝ) * eval c.2 s t ^ 2).sum +
      (gs.map fun g => eval g.2.1 s t * eval g.2.2 s t ^ 2).sum)) = 0 := by
    linear_combination -key
  have ne : (denLcm P : ℝ) * D ≠ 0 := by positivity
  linarith [(mul_eq_zero.1 this).resolve_left ne]

/-- The weighted-squares leaf: `true` exactly when `0 ≤ cᵢ` for every pair of `cs`, `0 < e` and
`Fits dⱼ gⱼ` for every triple `(dⱼ, gⱼ, Sⱼ)` of `gs`, `squaresId P cs gs`, and, for every triple,
`zeroTable gⱼ || zeroTable Sⱼ || certifyAffine dⱼ e L1 L2 gⱼ 0` are all `true`. They are tested in
this order and the test stops at the first failure, so a negative weight or a misshapen
certificate rejects before the identity is computed, and the identity before a Bernstein
certificate; no certificate is computed for a zero term. -/
def squaresLeaf (e : ℤ) (L1 L2 : ℤ × ℤ × ℤ) (P : List (List ℚ)) (cs : List (ℚ × List (List ℚ)))
    (gs : List (ℕ × List (List ℚ) × List (List ℚ))) : Bool :=
  cs.all (fun c => decide (0 ≤ c.1)) &&
    gs.all (fun g => decide (0 < e) && decide (Fits g.1 g.2.1)) && squaresId P cs gs &&
    gs.all fun g => zeroTable g.2.1 || zeroTable g.2.2 || certifyAffine g.1 e L1 L2 g.2.1 0

private theorem squares_nonneg {cs : List (ℚ × List (List ℚ))}
    (hcs : (cs.all fun c => decide (0 ≤ c.1)) = true) (s t : ℝ) :
    0 ≤ (cs.map fun c => (c.1 : ℝ) * eval c.2 s t ^ 2).sum := by
  apply List.sum_nonneg
  intro v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
  have : (0 : ℝ) ≤ c.1 := by
    have := List.all_eq_true.1 hcs c hc
    exact_mod_cast of_decide_eq_true this
  positivity

/-- Soundness of the weighted-squares leaf: `0 ≤ P` at every point of the closed chart image. -/
theorem squaresLeaf_nonneg {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ} {P : List (List ℚ)}
    {cs : List (ℚ × List (List ℚ))} {gs : List (ℕ × List (List ℚ) × List (List ℚ))}
    (h : squaresLeaf e L1 L2 P cs gs = true) {x z : ℝ} (tri : InTriangle x z) :
    0 ≤ eval P (affine L1 e x z) (affine L2 e x z) := by
  simp only [squaresLeaf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hcs, -⟩, hid⟩, hgs⟩ := h
  rw [eval_eq_of_squaresId hid]
  refine add_nonneg (squares_nonneg hcs _ _) (List.sum_nonneg ?_)
  intro v hv
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hv
  have hg' := List.all_eq_true.1 hgs g hg
  simp only [Bool.or_eq_true] at hg'
  rcases hg' with (h0 | h0) | hc
  · rw [eval_eq_zero_of_zeroTable h0, zero_mul]
  · rw [eval_eq_zero_of_zeroTable h0]
    simp
  · have : 0 ≤ eval g.2.1 (affine L1 e x z) (affine L2 e x z) := by
      simpa using le_eval_affine_of_certify hc tri
    positivity

/-- With no certified weights, the weighted-squares leaf gives `0 ≤ P` at every real point. -/
theorem squaresLeaf_nonneg_of_nil {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ} {P : List (List ℚ)}
    {cs : List (ℚ × List (List ℚ))} (h : squaresLeaf e L1 L2 P cs [] = true) (s t : ℝ) :
    0 ≤ eval P s t := by
  simp only [squaresLeaf, Bool.and_eq_true] at h
  rw [eval_eq_of_squaresId h.1.2]
  simpa using squares_nonneg h.1.1.1 s t

/-! ## Face zeros -/

section Faces

variable [CommRing α]

theorem rowForm_eq_zero_of_terms (f : α →+* ℝ) (n : ℕ) (r : List α) (z y : ℝ)
    (terms : ∀ j, f (rowAt r j) * z ^ j * y ^ (n - j) = 0) : rowForm f n r z y = 0 := by
  induction r generalizing n with
  | nil => rfl
  | cons c r ih =>
    have h0 : f c * y ^ n = 0 := by simpa [rowAt] using terms 0
    by_cases hz : z = 0
    · simp [rowForm, h0, hz]
    · have rest : rowForm f (n - 1) r z y = 0 := ih (n - 1) fun j => by
        have := terms (j + 1)
        simp only [rowAt] at this
        rw [show n - (j + 1) = n - 1 - j by omega, pow_succ] at this
        have : z * (f (rowAt r j) * z ^ j * y ^ (n - 1 - j)) = 0 := by linear_combination this
        exact (mul_eq_zero.1 this).resolve_left hz
      simp [rowForm, h0, rest]

/-- `form` vanishes when each of its terms does, for every `n` and every table. -/
theorem form_eq_zero_of_terms (f : α →+* ℝ) (n : ℕ) (T : List (List α)) (x z y : ℝ)
    (terms : ∀ i j, f (entry T i j) * x ^ i * z ^ j * y ^ (n - i - j) = 0) :
    form f n T x z y = 0 := by
  induction T generalizing n with
  | nil => rfl
  | cons r T ih =>
    have h0 : rowForm f n r z y = 0 :=
      rowForm_eq_zero_of_terms f n r z y fun j => by simpa [entry] using terms 0 j
    by_cases hx : x = 0
    · simp [form, h0, hx]
    · have rest : form f (n - 1) T x z y = 0 := ih (n - 1) fun i j => by
        have := terms (i + 1) j
        simp only [entry] at this
        rw [show n - (i + 1) - j = n - 1 - i - j by omega, pow_succ] at this
        have : x * (f (entry T i j) * x ^ i * z ^ j * y ^ (n - 1 - i - j)) = 0 := by
          linear_combination this
        exact (mul_eq_zero.1 this).resolve_left hx
      simp [form, h0, rest]

end Faces

/-- For a table with nonnegative entries, every `n`, and a point with nonnegative coordinates at
which `form` vanishes, every term vanishes. -/
theorem term_eq_zero_of_form_eq_zero {n : ℕ} {T : List (List ℤ)}
    (nonneg : ∀ i j, 0 ≤ entry T i j) {x z y : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (zero : form (Int.castRingHom ℝ) n T x z y = 0) (i j : ℕ) :
    ((entry T i j : ℤ) : ℝ) * x ^ i * z ^ j * y ^ (n - i - j) = 0 := by
  have le := entry_mul_le_form n T i j hx hz hy nonneg
  have : (0 : ℝ) ≤ entry T i j := by exact_mod_cast nonneg i j
  have ge : 0 ≤ ((entry T i j : ℤ) : ℝ) * x ^ i * z ^ j * y ^ (n - i - j) := by positivity
  linarith

/-- For a table with nonnegative entries and every `n`, if `form` vanishes at a point with
nonnegative coordinates, it vanishes at every point with nonnegative coordinates that are zero
wherever those of the first point are. -/
theorem form_eq_zero_of_support {n : ℕ} {T : List (List ℤ)} (nonneg : ∀ i j, 0 ≤ entry T i j)
    {x z y x' z' y' : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (zero : form (Int.castRingHom ℝ) n T x z y = 0) (sx : x = 0 → x' = 0) (sz : z = 0 → z' = 0)
    (sy : y = 0 → y' = 0) : form (Int.castRingHom ℝ) n T x' z' y' = 0 := by
  apply form_eq_zero_of_terms
  intro i j
  have h := term_eq_zero_of_form_eq_zero nonneg hx hz hy zero i j
  simp only [mul_eq_zero, pow_eq_zero_iff', eq_intCast] at h ⊢
  rcases h with ((h | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr ⟨sx h.1, h.2⟩))
  · exact Or.inl (Or.inr ⟨sz h.1, h.2⟩)
  · exact Or.inr ⟨sy h.1, h.2⟩

/-- `certifyInt d N D 0 = true` makes every entry of `homogenize d N` nonnegative. -/
theorem entry_nonneg_of_certifyInt_zero {d : ℕ} {N : List (List ℤ)} {D : ℤ}
    (h : certifyInt d N D 0 = true) (i j : ℕ) : 0 ≤ entry (homogenize d N) i j := by
  simpa using entryBound_of_certifyInt h i j

/-- Face zeros for the integer check with bound `0`, for every `d`, `N` and `D`. -/
theorem evalWith_eq_zero_of_certifyInt {d : ℕ} {N : List (List ℤ)} {D : ℤ}
    (h : certifyInt d N D 0 = true) {x z x' z' : ℝ} (tri : InTriangle x z)
    (zero : evalWith (Int.castRingHom ℝ) N x z = 0) (tri' : InTriangle x' z')
    (sx : x = 0 → x' = 0) (sz : z = 0 → z' = 0) (sy : x + z = 1 → x' + z' = 1) :
    evalWith (Int.castRingHom ℝ) N x' z' = 0 := by
  obtain ⟨hx, hz, hxz⟩ := tri
  obtain ⟨hx', hz', hxz'⟩ := tri'
  rw [← form_homogenize _ d N (by ring : x + z + (1 - x - z) = 1)] at zero
  rw [← form_homogenize _ d N (by ring : x' + z' + (1 - x' - z') = 1)]
  exact form_eq_zero_of_support (entry_nonneg_of_certifyInt_zero h) hx hz (by linarith) zero sx
    sz fun hy => by linarith [sy (by linarith)]

/-- Face zeros for `certify d P 0`, for every `d`: if `P` vanishes at a point `(x, z)` of the
closed triangle, it vanishes at every point of the closed triangle whose coordinates `x'`, `z'`,
`1 - x' - z'` are zero wherever `x`, `z`, `1 - x - z` are. -/
theorem eval_eq_zero_of_certify {d : ℕ} {P : List (List ℚ)} (h : certify d P 0 = true)
    {x z x' z' : ℝ} (tri : InTriangle x z) (zero : eval P x z = 0) (tri' : InTriangle x' z')
    (sx : x = 0 → x' = 0) (sz : z = 0 → z' = 0) (sy : x + z = 1 → x' + z' = 1) :
    eval P x' z' = 0 := by
  have hD : (denLcm P : ℝ) ≠ 0 := by exact_mod_cast (denLcm_pos P).ne'
  have key := evalWith_eq_zero_of_certifyInt h tri
    (by rw [evalWith_clearWith _ P (dvd_denLcm P), zero, mul_zero]) tri' sx sz sy
  rw [evalWith_clearWith _ P (dvd_denLcm P)] at key
  exact (mul_eq_zero.1 key).resolve_left hD

/-- Coefficients at a zero, for every `d`: if `certify d P 0 = true` and `P` vanishes at a point
`(x, z)` of the closed triangle, every entry `(i, j)` of the cleared homogeneous table whose
monomial `x^i z^j (1 - x - z)^(d-i-j)` is nonzero there vanishes, and so does
`bernsteinAt d P i j`. -/
theorem entry_eq_zero_of_certify {d : ℕ} {P : List (List ℚ)} (h : certify d P 0 = true)
    {x z : ℝ} (tri : InTriangle x z) (zero : eval P x z = 0) {i j : ℕ}
    (mono : x ^ i * z ^ j * (1 - x - z) ^ (d - i - j) ≠ 0) :
    entry (homogenize d (clearWith (denLcm P) P)) i j = 0 ∧ bernsteinAt d P i j = 0 := by
  obtain ⟨hx, hz, hxz⟩ := tri
  have form0 : form (Int.castRingHom ℝ) d (homogenize d (clearWith (denLcm P) P)) x z
      (1 - x - z) = 0 := by
    rw [form_homogenize _ _ _ (by ring), evalWith_clearWith _ P (dvd_denLcm P), zero, mul_zero]
  have term := term_eq_zero_of_form_eq_zero (entry_nonneg_of_certifyInt_zero h) hx hz
    (by linarith) form0 i j
  have hentry : entry (homogenize d (clearWith (denLcm P) P)) i j = 0 := by
    have : ((entry (homogenize d (clearWith (denLcm P) P)) i j : ℤ) : ℝ) *
        (x ^ i * z ^ j * (1 - x - z) ^ (d - i - j)) = 0 := by linear_combination term
    exact_mod_cast (mul_eq_zero.1 this).resolve_right mono
  refine ⟨hentry, ?_⟩
  simp [bernsteinAt, ratioAt, hentry]

/-- At an interior zero, `certify d P 0 = true` forces `P = 0` on the whole closed triangle, for
every `d`. -/
theorem eval_eq_zero_of_certify_interior {d : ℕ} {P : List (List ℚ)} (h : certify d P 0 = true)
    {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hxz : x + z < 1) (zero : eval P x z = 0) {x' z' : ℝ}
    (tri' : InTriangle x' z') : eval P x' z' = 0 :=
  eval_eq_zero_of_certify h ⟨hx.le, hz.le, hxz.le⟩ zero tri' (fun h => absurd h hx.ne')
    (fun h => absurd h hz.ne') (fun h => absurd h hxz.ne)

/-- Face zeros for `certifyAffine d e L1 L2 P 0`, for every `d`, on the closed chart image. -/
theorem eval_affine_eq_zero_of_certifyAffine {d : ℕ} {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ}
    {P : List (List ℚ)} (h : certifyAffine d e L1 L2 P 0 = true) {x z x' z' : ℝ}
    (tri : InTriangle x z) (zero : eval P (affine L1 e x z) (affine L2 e x z) = 0)
    (tri' : InTriangle x' z') (sx : x = 0 → x' = 0) (sz : z = 0 → z' = 0)
    (sy : x + z = 1 → x' + z' = 1) : eval P (affine L1 e x' z') (affine L2 e x' z') = 0 := by
  simp only [certifyAffine, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨he, fits⟩, check⟩ := h
  have hD : ((e ^ d * denLcm P : ℤ) : ℝ) ≠ 0 := by
    have := denLcm_pos P
    exact_mod_cast (Int.mul_pos (pow_pos he d) (by exact_mod_cast this)).ne'
  have key := evalWith_eq_zero_of_certifyInt check tri
    (by rw [evalWith_compose_clear d he L1 L2 P fits, zero, mul_zero]) tri' sx sz sy
  rw [evalWith_compose_clear d he L1 L2 P fits] at key
  exact (mul_eq_zero.1 key).resolve_left hD

/-- At an interior point of the triangle, a zero of `P` on the chart and
`certifyAffine d e L1 L2 P 0 = true` force `P = 0` on the whole closed chart image. -/
theorem eval_affine_eq_zero_of_certifyAffine_interior {d : ℕ} {e : ℤ} {L1 L2 : ℤ × ℤ × ℤ}
    {P : List (List ℚ)} (h : certifyAffine d e L1 L2 P 0 = true) {x z : ℝ} (hx : 0 < x)
    (hz : 0 < z) (hxz : x + z < 1) (zero : eval P (affine L1 e x z) (affine L2 e x z) = 0)
    {x' z' : ℝ} (tri' : InTriangle x' z') :
    eval P (affine L1 e x' z') (affine L2 e x' z') = 0 :=
  eval_affine_eq_zero_of_certifyAffine h ⟨hx.le, hz.le, hxz.le⟩ zero tri'
    (fun h => absurd h hx.ne') (fun h => absurd h hz.ne') (fun h => absurd h hxz.ne)

/-! ## Division by `z` -/

section Shift

variable [CommRing α]

theorem entry_homogenizeRow_zero_cons (n : ℕ) (r : List α) (i j : ℕ) :
    entry (homogenizeRow n (0 :: r)) i (j + 1) = entry (homogenizeRow (n - 1) r) i j := by
  simp [homogenizeRow_cons, entry_add, entry_smul]

/-- For every `n` and every table `N`, entry `(i, j + 1)` of the homogeneous table of `z N` in
degree `n` is entry `(i, j)` of that of `N` in degree `n - 1`. -/
theorem entry_homogenize_shiftZ (n : ℕ) (N : List (List α)) (i j : ℕ) :
    entry (homogenize n (shiftZ N)) i (j + 1) = entry (homogenize (n - 1) N) i j := by
  induction N generalizing n i with
  | nil => simp [shiftZ]
  | cons r N ih =>
    rw [show shiftZ (r :: N) = (0 :: r) :: shiftZ N from rfl, homogenize_cons, homogenize_cons,
      entry_add, entry_add, entry_homogenizeRow_zero_cons]
    cases i with
    | zero => simp
    | succ i => simp only [entry_shiftX_succ, ih]

end Shift

/-- Face zeros of the quotient by `z`, for every `d`: if `certify d (shiftZ Q) 0 = true`, the
data `shiftZ Q` being `z Q`, and `Q` vanishes at a point `(x, z)` of the closed triangle, then `Q`
vanishes at every point of the closed triangle whose coordinates `x'`, `z'`, `1 - x' - z'` are
zero wherever `x`, `z`, `1 - x - z` are. -/
theorem eval_eq_zero_of_certify_shiftZ {d : ℕ} {Q : List (List ℚ)}
    (h : certify d (shiftZ Q) 0 = true) {x z x' z' : ℝ} (tri : InTriangle x z)
    (zero : eval Q x z = 0) (tri' : InTriangle x' z') (sx : x = 0 → x' = 0)
    (sz : z = 0 → z' = 0) (sy : x + z = 1 → x' + z' = 1) : eval Q x' z' = 0 := by
  set D := denLcm (shiftZ Q)
  have dvd : ∀ r ∈ Q, ∀ c ∈ r, c.den ∣ D := fun r hr c hc =>
    dvd_denLcm (shiftZ Q) (0 :: r) (List.mem_map.2 ⟨r, hr, rfl⟩) c (List.mem_cons_of_mem _ hc)
  have hclear : clearWith D (shiftZ Q) = shiftZ (clearWith D Q) := by
    simp [clearWith, shiftZ, Function.comp_def]
  have nonneg : ∀ i j, 0 ≤ entry (homogenize (d - 1) (clearWith D Q)) i j := fun i j => by
    have := entry_nonneg_of_certifyInt_zero h i (j + 1)
    rwa [hclear, entry_homogenize_shiftZ] at this
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast (denLcm_pos _).ne'
  obtain ⟨hx, hz, hxz⟩ := tri
  obtain ⟨hx', hz', hxz'⟩ := tri'
  have f0 : form (Int.castRingHom ℝ) (d - 1) (homogenize (d - 1) (clearWith D Q)) x z
      (1 - x - z) = 0 := by
    rw [form_homogenize _ _ _ (by ring), evalWith_clearWith _ Q dvd, zero, mul_zero]
  have key := form_eq_zero_of_support (x' := x') (z' := z') (y' := 1 - x' - z') nonneg hx hz
    (by linarith) f0 sx sz fun hy => by linarith [sy (by linarith)]
  rw [form_homogenize _ _ _ (by ring), evalWith_clearWith _ Q dvd] at key
  exact (mul_eq_zero.1 key).resolve_left hD

end Max.SimplexBernsteinLeaves

/-- info: 'Max.SimplexBernsteinLeaves.factorLeaf_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.factorLeaf_le

/-- info: 'Max.SimplexBernsteinLeaves.factorLeaf_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.factorLeaf_nonneg

/-- info: 'Max.SimplexBernsteinLeaves.factorLeaf_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.factorLeaf_eq_zero

/-- info: 'Max.SimplexBernsteinLeaves.le_of_factorId' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.le_of_factorId

/-- info: 'Max.SimplexBernsteinLeaves.squaresLeaf_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.squaresLeaf_nonneg

/-- info: 'Max.SimplexBernsteinLeaves.squaresLeaf_nonneg_of_nil' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.squaresLeaf_nonneg_of_nil

/-- info: 'Max.SimplexBernsteinLeaves.form_eq_zero_of_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.form_eq_zero_of_support

/-- info: 'Max.SimplexBernsteinLeaves.eval_eq_zero_of_certify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.eval_eq_zero_of_certify

/-- info: 'Max.SimplexBernsteinLeaves.entry_eq_zero_of_certify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.entry_eq_zero_of_certify

/-- info: 'Max.SimplexBernsteinLeaves.eval_affine_eq_zero_of_certifyAffine' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.eval_affine_eq_zero_of_certifyAffine

/-- info: 'Max.SimplexBernsteinLeaves.eval_eq_zero_of_certify_shiftZ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SimplexBernsteinLeaves.eval_eq_zero_of_certify_shiftZ
