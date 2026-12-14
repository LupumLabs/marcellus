import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent power covers at a singular terminal comparison

The two moving turns have central forms `diag(λ², λ, 1)` and
`diag(1, λ, λ²)`. Between the fixed line projections onto `s = (1,1,1)`
and `t = (100,−20,1)` their signed scalar is `(10u−v)²` at independent
powers `u,v`. The exact quadratic gate is strict for every finite pair of
dyadic powers. Its limit along both moving runs has a one-dimensional kernel.

An unconditional finite hull for the first run cannot pass the terminal gates
against every actual second power. Each vertex would have bounded ratio of
linear to quadratic coordinates, while the ratio on the orbit diverges.
The obstruction permits arbitrary real vertices and any finite prefix.
-/

namespace Max.WhitneyIndependentHullObstruction

open Filter Topology
open scoped BigOperators

set_option autoImplicit false
noncomputable section

/-- The suffix evaluates a vertex in its three observable coordinates. -/
def gate (a b d v : ℝ) : ℝ := 100 * a - 20 * b * v + d * v ^ 2

theorem gate_on_powers (u v : ℝ) : gate (u ^ 2) u 1 v = (10 * u - v) ^ 2 := by
  unfold gate
  ring

/-- On the face where the limiting constant term vanishes, division by the
positive suffix parameter exposes the sign of the linear coordinate. -/
theorem vertex_face {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hpos : ∀ m, 0 < v m) (a b d : ℝ) (h : ∀ m, 0 ≤ gate a b d (v m)) :
    0 ≤ a ∧ (a = 0 → b ≤ 0) := by
  have hlim : Tendsto (fun m => gate a b d (v m)) atTop (𝓝 (100 * a)) := by
    simpa only [gate, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (tendsto_const_nhds (x := 100 * a) |>.sub (hv.const_mul (20 * b))).add
        ((hv.pow 2).const_mul d)
  constructor
  · have := ge_of_tendsto' hlim h
    linarith
  · intro ha
    have hlin : ∀ m, 0 ≤ -(20 * b) + d * v m := by
      intro m
      apply nonneg_of_mul_nonneg_left _ (hpos m)
      have hm := h m
      rw [gate, ha] at hm
      nlinarith only [hm]
    have lim : Tendsto (fun m => -(20 * b) + d * v m) atTop (𝓝 (-(20 * b))) := by
      simpa only [mul_zero, add_zero] using (hv.const_mul d).const_add (-(20 * b))
    have := ge_of_tendsto' lim hlin
    linarith

/-- A finite family satisfying the suffix tests has a common linear envelope,
including when some vertices lie exactly on the limiting face. -/
theorem finite_vertex_envelope {ι : Type*} [Fintype ι]
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0)) (hpos : ∀ m, 0 < v m)
    (a b d : ι → ℝ) (hg : ∀ i m, 0 ≤ gate (a i) (b i) (d i) (v m)) :
    ∃ C : ℝ, ∀ i, b i ≤ C * a i := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i => b i / a i)).bddAbove
  refine ⟨C, fun i => ?_⟩
  obtain ⟨ha, hb⟩ := vertex_face hv hpos _ _ _ (hg i)
  rcases ha.eq_or_lt with hi | hi
  · simpa [← hi] using hb hi.symm
  · exact (div_le_iff₀ hi).mp (hC (Set.mem_range_self i))

/-- Even nonnegative *conic* weights cannot represent the independently tested
tail. Convex weights, invariant transition witnesses and arbitrary finite exact
prefixes are therefore covered by this obstruction. Each vertex must pass all
actual suffix depths. The statement allows different positive sequences for
the two runs. -/
theorem no_independent_cover {ι : Type*} [Fintype ι] {u v : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hup : ∀ n, 0 < u n)
    (hv : Tendsto v atTop (𝓝 0)) (hvp : ∀ m, 0 < v m)
    (a b d : ι → ℝ) (hg : ∀ i m, 0 ≤ gate (a i) (b i) (d i) (v m)) :
    ¬ (∀ n, ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, w i * a i) = (u n) ^ 2 ∧ (∑ i, w i * b i) = u n) := by
  intro hcover
  obtain ⟨C, hC⟩ := finite_vertex_envelope hv hvp a b d hg
  have hbound (n : ℕ) : 1 ≤ C * u n := by
    obtain ⟨w, hw, hqa, hqb⟩ := hcover n
    have hle : u n ≤ C * (u n) ^ 2 := by
      calc
        u n = ∑ i, w i * b i := hqb.symm
        _ ≤ ∑ i, w i * (C * a i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hC i) (hw i)
        _ = C * ∑ i, w i * a i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = C * (u n) ^ 2 := by rw [hqa]
    apply le_of_mul_le_mul_right _ (hup n)
    linarith only [show (C * u n) * u n = C * (u n) ^ 2 by ring, hle]
  have lim : Tendsto (fun n => C * u n) atTop (𝓝 0) := by simpa using hu.const_mul C
  have := ge_of_tendsto' lim hbound
  linarith

abbrev State := Fin 3 → ℝ

def read (x : State) : ℝ := x 0 + x 1 + x 2

def normSq (x : State) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- Orthogonal projection onto the input line. -/
def inputLine (x : State) : State := fun _ => read x / 3

/-- Orthogonal projection onto the output line. -/
def outputLine (x : State) : State :=
  let z := (100 * x 0 - 20 * x 1 + x 2) / 10401
  ![100 * z, -20 * z, z]

def firstTurn (u : ℝ) (x : State) : State := ![u ^ 2 * x 0, u * x 1, x 2]

def secondTurn (v : ℝ) (x : State) : State := ![x 0, v * x 1, v ^ 2 * x 2]

private def dot (x y : State) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

private def tRead (x : State) : ℝ := 100 * x 0 - 20 * x 1 + x 2

/-- The full eleven-dimensional Gram quadratic. Center and moving-label
metrics are identities. The two line metrics are 3 and 10401. The blocks to
the center are the columns `s,t` and the diagonal operators
`Bₚ = firstTurn σ`, `Bq = secondTurn σ`. Every cross-peripheral block is the
product through the center, so the direct and through-center bridges agree. -/
def jointGram (σ : ℝ) (x : State) (a : ℝ) (p q : State) (b : ℝ) : ℝ :=
  let P := firstTurn σ p
  let Q := secondTurn σ q
  normSq x + 3 * a ^ 2 + normSq p + normSq q + 10401 * b ^ 2 +
    2 * (a * read x + dot x P + dot x Q + b * tRead x +
      a * read P + a * read Q + 81 * a * b + dot P Q + b * tRead P + b * tRead Q)

/-- Completing the center square leaves the two positive Schur blocks
`I−Bₚ²` and `I−Bq²`. The actual moving eigenvalues are `σ²` and `σ⁴`. -/
theorem jointGram_schur (σ : ℝ) (x : State) (a : ℝ) (p q : State) (b : ℝ) :
    jointGram σ x a p q b =
      normSq (fun i => x i + a + firstTurn σ p i + secondTurn σ q i +
        b * (![100, -20, 1] : State) i) +
      (1 - σ ^ 4) * (p 0 ^ 2 + q 2 ^ 2) + (1 - σ ^ 2) * (p 1 ^ 2 + q 1 ^ 2) := by
  simp [jointGram, firstTurn, secondTurn, normSq, dot, read, tRead]
  ring

theorem jointGram_nonnegative {σ : ℝ} (hs : 0 ≤ σ) (hs₁ : σ ≤ 1)
    (x : State) (a : ℝ) (p q : State) (b : ℝ) : 0 ≤ jointGram σ x a p q b := by
  have h₂ : 0 ≤ 1 - σ ^ 2 := sub_nonneg.mpr (pow_le_one₀ hs hs₁)
  have h₄ : 0 ≤ 1 - σ ^ 4 := sub_nonneg.mpr (pow_le_one₀ hs hs₁)
  rw [jointGram_schur]
  unfold normSq
  positivity

theorem firstTurn_iterate (r : ℝ) (n : ℕ) (x : State) :
    (firstTurn r)^[n] x = firstTurn (r ^ n) x := by
  induction n with
  | zero => funext i; fin_cases i <;> simp [firstTurn]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    funext i
    fin_cases i <;> simp [firstTurn] <;> ring

theorem secondTurn_iterate (r : ℝ) (n : ℕ) (x : State) :
    (secondTurn r)^[n] x = secondTurn (r ^ n) x := by
  induction n with
  | zero => funext i; fin_cases i <;> simp [secondTurn]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    funext i
    fin_cases i <;> simp [secondTurn] <;> ring

/-- Rank-one return with rational scalar `r`, in unnormalized coordinates. -/
def lineReturn (r : ℝ) (x : State) : State :=
  let z := r * read x / 31203
  ![100 * z, -20 * z, z]

theorem physical_product (u v : ℝ) (x : State) :
    outputLine (secondTurn v (firstTurn u (inputLine x))) =
      lineReturn ((10 * u - v) ^ 2) x := by
  funext i
  fin_cases i <;> simp [lineReturn, outputLine, firstTurn, secondTurn, inputLine] <;> ring

/-- After the input line, any first-turn matrix is observed only through
its three entries on the vector `s`. This formula permits arbitrary vertices. -/
theorem vertex_product (z : State) (v : ℝ) (x : State) :
    outputLine (secondTurn v (fun i => z i * read x / 3)) =
      lineReturn (gate (z 0) (z 1) (z 2) v) x := by
  funext i
  fin_cases i <;> simp [lineReturn, outputLine, secondTurn, gate] <;> ring

/-- Signed terminal slack for the central identity metric and read `s`.
The squared dual norm of the read is three. -/
def gainSlack (K r : ℝ) (x : State) : ℝ :=
  3 * K * (normSq x - normSq (lineReturn r x)) - (read (lineReturn r x) - read x) ^ 2

abbrev slack := gainSlack 1

def margin (r : ℝ) : ℝ := r * (162 * 31203 - 37764 * r) / 31203 ^ 2

theorem slack_factor (r : ℝ) (x : State) :
    slack r x = (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2 +
      (read x) ^ 2 * margin r := by
  simp [slack, gainSlack, normSq, lineReturn, read, margin]
  ring

theorem terminal_nonnegative_iff (r : ℝ) :
    (∀ x, 0 ≤ slack r x) ↔ 0 ≤ r ∧ 37764 * r ≤ 162 * 31203 := by
  have sign : 0 ≤ margin r ↔ 0 ≤ r ∧ 37764 * r ≤ 162 * 31203 := by
    rw [margin, le_div_iff₀ (by norm_num : (0 : ℝ) < 31203 ^ 2), zero_mul]
    constructor
    · intro h
      rcases mul_nonneg_iff.mp h with h | h
      · exact ⟨h.1, by linarith [h.2]⟩
      · linarith [h.1, h.2]
    · rintro ⟨h₁, h₂⟩
      exact mul_nonneg h₁ (sub_nonneg.mpr h₂)
  constructor
  · intro h
    apply sign.mp
    have hx := h (fun _ => 1)
    rw [slack_factor] at hx
    norm_num [read] at hx
    linarith
  · intro h x
    rw [slack_factor]
    have hm := sign.mpr h
    positivity

/-- The closure has zero slack precisely along the input line. -/
theorem closure_equality (x : State) :
    slack 0 x = 0 ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  rw [slack_factor]
  simp only [margin, zero_mul, zero_div, mul_zero, add_zero]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2),
      sq_nonneg (x 2 - x 0)]
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

private theorem positive_of_margin {r : ℝ} (hr : 0 < margin r) (x : State) (hx : x ≠ 0) :
    0 < slack r x := by
  have h₀ : 0 ≤ slack 0 x := (terminal_nonnegative_iff 0).mpr (by norm_num) x
  have he : slack r x = slack 0 x + (read x) ^ 2 * margin r := by
    rw [slack_factor r, slack_factor 0]
    simp only [margin, zero_mul, zero_div, mul_zero, add_zero]
  rw [he]
  by_cases hs : read x = 0
  · simp only [hs, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    apply lt_of_le_of_ne h₀
    intro hzero
    obtain ⟨h₁, h₂⟩ := (closure_equality x).mp hzero.symm
    have hx₂ : x 2 = 0 := by rw [read, h₁, h₂] at hs; linarith
    apply hx
    funext i
    fin_cases i <;> simp [h₁, h₂, hx₂]
  · exact add_pos_of_nonneg_of_pos h₀ (mul_pos (sq_pos_of_ne_zero hs) hr)

theorem physical_strict {u v : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ 1) (hv : 0 ≤ v)
    (hv₁ : v ≤ 1) (hne : 10 * u ≠ v) (x : State) (hx : x ≠ 0) :
    0 < slack ((10 * u - v) ^ 2) x := by
  have lo : 0 ≤ 10 + (10 * u - v) := by linarith
  have hi : 0 ≤ 10 - (10 * u - v) := by linarith
  have upper : (10 * u - v) ^ 2 ≤ 100 := by nlinarith [mul_nonneg lo hi]
  apply positive_of_margin _ x hx
  exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by linarith)) (by norm_num)

def dyadic (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem dyadic_pos (n : ℕ) : 0 < dyadic n := by unfold dyadic; positivity

private theorem dyadic_anti : Antitone dyadic :=
  pow_right_anti₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private theorem dyadic_not_tenth (k : ℕ) : 10 * dyadic k ≠ 1 := by
  by_cases hk : k ≤ 3
  · have h := dyadic_anti hk
    norm_num [dyadic] at h ⊢
    linarith
  · have h := dyadic_anti (show 4 ≤ k by omega)
    norm_num [dyadic] at h ⊢
    linarith

theorem dyadic_separation (n m : ℕ) : 10 * dyadic n ≠ dyadic m := by
  by_cases hmn : m ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have he : dyadic (m + k) = dyadic m * dyadic k := pow_add _ _ _
    rw [he]
    intro h
    apply dyadic_not_tenth k
    apply mul_left_cancel₀ (dyadic_pos m).ne'
    linarith only [show dyadic m * (10 * dyadic k) = 10 * (dyadic m * dyadic k) by ring,
      h, mul_one (dyadic m)]
  · have h := dyadic_anti (Nat.le_of_not_ge hmn)
    linarith [dyadic_pos n]

/-- Every finite dyadic return has positive slack on all nonzero states. Taking
exponents in multiples of any positive integer supplies the collision family
with moving roots `2⁻ᵏ` and `2⁻²ᵏ`. -/
theorem dyadic_terminal_strict (n m : ℕ) (x : State) (hx : x ≠ 0) :
    0 < slack ((10 * dyadic n - dyadic m) ^ 2) x := by
  have hb (i : ℕ) : dyadic i ≤ 1 := by
    simpa [dyadic] using dyadic_anti (Nat.zero_le i)
  exact physical_strict (dyadic_pos n).le (hb n) (dyadic_pos m).le (hb m)
    (dyadic_separation n m) x hx

private theorem powers_tendsto {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (N : ℕ) :
    Tendsto (fun n : ℕ => r ^ (N + n)) atTop (𝓝 0) := by
  simpa [pow_add] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁).const_mul (r ^ N)

/-- The positive finite slacks approach a sharp comparison on the diagonal in
the two depth indices. Independent finite anchors and dyadic spacings give the
same least coefficient. -/
theorem dyadic_sharp (k N M : ℕ) (hk : 0 < k) :
    IsLeast {K : ℝ | ∀ (n m : ℕ) (x : State), 0 ≤ gainSlack K
      ((10 * dyadic (k * (N + n)) - dyadic (k * (M + m))) ^ 2) x} 1 := by
  constructor
  · intro n m x
    by_cases hx : x = 0
    · simp [hx, gainSlack, lineReturn, normSq, read]
    · exact (dyadic_terminal_strict _ _ x hx).le
  · intro K hK
    have hd (A : ℕ) :
        Tendsto (fun n : ℕ => dyadic (k * (A + n))) atTop (𝓝 0) := by
      have lt₁ : dyadic k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
      simpa only [dyadic, pow_mul] using powers_tendsto (dyadic_pos k) lt₁ A
    have hr : Tendsto (fun n : ℕ =>
        (10 * dyadic (k * (N + n)) - dyadic (k * (M + n))) ^ 2) atTop (𝓝 0) := by
      simpa using (((hd N).const_mul 10).sub (hd M)).pow 2
    have hc : Continuous (fun r : ℝ => gainSlack K r (fun _ => 1)) := by
      simp [gainSlack, lineReturn, normSq, read]
      fun_prop
    have hlim := ge_of_tendsto' ((hc.tendsto 0).comp hr) (fun n => hK n n (fun _ => 1))
    norm_num [gainSlack, lineReturn, normSq, read] at hlim
    change ((0 : ℝ) - 3) ^ 2 ≤ 3 * K * (3 - 0 ^ 2) at hlim
    linarith

/-- No finite set of first-turn responses can cover a tail if each proposed
vertex must satisfy the signed terminal test against all actual suffix powers.
Both anchors are arbitrary and the mixture may depend on the first depth. -/
theorem no_terminal_hull {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (N M : ℕ) (z : ι → State)
    (safe : ∀ i m x, 0 ≤ slack (gate (z i 0) (z i 1) (z i 2) (r ^ (M + m))) x) :
    ¬ (∀ n, ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ j, (∑ i, w i * z i j) = firstTurn (r ^ (N + n)) (fun _ => 1) j) := by
  apply fun cover => no_independent_cover
    (powers_tendsto hr hr₁ N) (fun n => pow_pos hr _) (powers_tendsto hr hr₁ M)
    (fun m => pow_pos hr _) (fun i => z i 0) (fun i => z i 1) (fun i => z i 2)
    (fun i m => ((terminal_nonnegative_iff _).mp (safe i m)).1) ?_
  intro n
  obtain ⟨w, hw, he⟩ := cover n
  exact ⟨w, hw, by simpa [firstTurn] using he 0, by simpa [firstTurn] using he 1⟩

/-- Both runs have this observable response, using reversed coordinate order
for the suffix row. -/
def response (u : ℝ) : State := ![u ^ 2, u, 1]

/-- The Cartesian leaf applies a suffix row to a first-run column. In suffix
coordinates the row corresponding to `y` is `(100 y₂, −20 y₁, y₀)`.
`suffixAtRoot` changes which vertex the checker selects first. -/
def leafScalar (suffixAtRoot : Bool) (root child : State) : ℝ :=
  let row : State := if suffixAtRoot then ![100 * root 2, -20 * root 1, root 0]
                     else ![root 2, -20 * root 1, 100 * root 0]
  ∑ k, row k * child k

private theorem leafScalar_sum {ι : Type*} [Fintype ι]
    (suffixAtRoot : Bool) (z : State) (y : ι → State) (w : ι → ℝ) :
    leafScalar suffixAtRoot z (fun k => ∑ i, w i * y i k) =
      ∑ i, w i * leafScalar suffixAtRoot z (y i) := by
  simp only [leafScalar, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

private theorem leafScalar_physical (suffixAtRoot : Bool) (z : State) (v : ℝ) :
    let c : ℝ := if suffixAtRoot then 100 else 1
    gate (z 0) (z 1) (z 2) (c * v) = c * leafScalar suffixAtRoot z (response v) := by
  cases suffixAtRoot <;> simp [gate, response, leafScalar, Fin.sum_univ_succ] <;> ring

/-- Independent depths still preclude a two-level finite replacement scheme
in either selection order. Each root vertex has its own child hull, which must
cover every physical depth of the other run. Only the root must use a single
finite set before that choice. Neither transition invariance nor normalization
of the nonnegative mixture weights is needed for the obstruction. -/
theorem no_conditional_terminal_hull {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] {u v : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hup : ∀ n, 0 < u n)
    (hv : Tendsto v atTop (𝓝 0)) (hvp : ∀ m, 0 < v m)
    (suffixAtRoot : Bool) (root : ι → State) (child : ∀ i, κ i → State)
    (safe : ∀ i j x, 0 ≤ slack (leafScalar suffixAtRoot (root i) (child i j)) x)
    (childCover : ∀ i m, ∃ w : κ i → ℝ, (∀ j, 0 ≤ w j) ∧
      ∀ k, (∑ j, w j * child i j k) = response (v m) k) :
    ¬ (∀ n, ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ k, (∑ i, w i * root i k) = response (u n) k) := by
  let c : ℝ := if suffixAtRoot then 100 else 1
  have hc : 0 < c := by cases suffixAtRoot <;> norm_num [c]
  have hg (i : ι) (m : ℕ) : 0 ≤ gate (root i 0) (root i 1) (root i 2) (c * v m) := by
    rw [leafScalar_physical suffixAtRoot (root i) (v m)]
    apply mul_nonneg hc.le
    obtain ⟨w, hw, he⟩ := childCover i m
    rw [← funext he, leafScalar_sum]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw j) (((terminal_nonnegative_iff _).mp (safe i j)).1)
  intro cover
  apply no_independent_cover hu hup (by simpa using hv.const_mul c)
    (fun m => mul_pos hc (hvp m)) _ _ _ hg
  intro n
  obtain ⟨w, hw, he⟩ := cover n
  exact ⟨w, hw, by simpa [response] using he 0, by simpa [response] using he 1⟩

end

end Max.WhitneyIndependentHullObstruction

/-- info: 'Max.WhitneyIndependentHullObstruction.no_terminal_hull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyIndependentHullObstruction.no_terminal_hull

/-- info: 'Max.WhitneyIndependentHullObstruction.no_conditional_terminal_hull' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyIndependentHullObstruction.no_conditional_terminal_hull

/-- info: 'Max.WhitneyIndependentHullObstruction.dyadic_terminal_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyIndependentHullObstruction.dyadic_terminal_strict

/-- info: 'Max.WhitneyIndependentHullObstruction.dyadic_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyIndependentHullObstruction.dyadic_sharp
