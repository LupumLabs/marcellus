import Max.Contact.WeakBlockTarget
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A path with two coordinates per vertex and fixed two-way coupling at the first
vertex. Here n counts the vertices after the first, so every physical path is nonempty.
The checks use the original residual pair and the Euclidean squared energy. -/

namespace Max.WeakBlockTarget.CoupledPath

set_option autoImplicit false

noncomputable section

abbrev Channel (n : ℕ) := Fin n → ℝ

/-- Dirichlet value beyond the last vertex. -/
def head : (n : ℕ) → Channel n → ℝ
  | 0, _ => 0
  | _ + 1, u => u 0

/-- The first row of the strong inverse, evaluated as a finite geometric series. -/
def first (a : ℝ) : (n : ℕ) → Channel n → ℝ
  | 0, _ => 0
  | n + 1, r => r 0 + a * first a n (Fin.tail r)

def strong (a : ℝ) : (n : ℕ) → Channel n → Channel n
  | 0, _ => 0
  | n + 1, u => Fin.cons (u 0 - a * head n (Fin.tail u)) (strong a n (Fin.tail u))

private theorem first_strong (a : ℝ) (n : ℕ) (u : Channel n) :
    first a n (strong a n u) = head n u := by
  induction n with
  | zero => rfl
  | succ n ih => simp [first, strong, head, ih]

/-- Back substitution on the path with a zero value off the right endpoint. -/
def restore (a : ℝ) : (n : ℕ) → Channel n → Channel n
  | 0, _ => 0
  | n + 1, r => Fin.cons (first a (n + 1) r) (restore a n (Fin.tail r))

private theorem head_restore (a : ℝ) (n : ℕ) (r : Channel n) :
    head n (restore a n r) = first a n r := by cases n <;> rfl

private theorem strong_restore (a : ℝ) (n : ℕ) (r : Channel n) :
    strong a n (restore a n r) = r := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih => simp [strong, restore, head_restore, first, ih]

private theorem restore_strong (a : ℝ) (n : ℕ) (u : Channel n) :
    restore a n (strong a n u) = u := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [restore, first_strong]
    simp [strong, head, ih]

abbrev Pair (n : ℕ) := Channel (n + 1) × Channel (n + 1)

/-- Original strong and coarse residuals. The coarse coordinates after vertex zero
pass through unchanged. -/
def residual {n : ℕ} (a η δ : ℝ) (x : Pair n) : Pair n :=
  (Fin.cons (x.1 0 - a * head n (Fin.tail x.1) - η * x.2 0) (strong a n (Fin.tail x.1)),
   Fin.cons (-η * x.1 0 + (η ^ 2 + δ) * x.2 0) (Fin.tail x.2))

def target {n : ℕ} (η δ : ℝ) (x : Pair n) : ℝ := x.1 0 + (δ - η) * x.2 0

def perturbed {n : ℕ} (η δ θ : ℝ) (x : Pair n) : ℝ := target η δ x + θ * x.2 0

private theorem strong_readout {n : ℕ} (a η δ : ℝ) (x : Pair n) :
    first a (n + 1) (residual a η δ x).1 = x.1 0 - η * x.2 0 := by
  simp [residual, first, first_strong]
  ring

theorem weak_equation {n : ℕ} (a η δ : ℝ) (x : Pair n) :
    δ * x.2 0 = (residual a η δ x).2 0 + η * first a (n + 1) (residual a η δ x).1 := by
  rw [strong_readout]
  simp [residual]
  ring

/-- Cancellation gives one and the same factor for every value of the weak parameter. -/
theorem exact_factor {n : ℕ} (a η δ : ℝ) (x : Pair n) :
    target η δ x = (1 + η) * first a (n + 1) (residual a η δ x).1 +
      (residual a η δ x).2 0 := by
  rw [strong_readout]
  simp [target, residual]
  ring

/-- At the singular endpoint a single coarse coordinate recovers the target. -/
theorem endpoint_factor {n : ℕ} (a : ℝ) {η : ℝ} (coupled : η ≠ 0) (x : Pair n) :
    target η 0 x = -(residual a η 0 x).2 0 / η := by
  simp [target, residual]
  field_simp
  ring

/-- Explicit inverse, used only for a nonzero weak parameter. -/
def reconstruct {n : ℕ} (a η δ : ℝ) (b : Pair n) : Pair n :=
  let w := (b.2 0 + η * first a (n + 1) b.1) / δ
  (Fin.cons (first a (n + 1) b.1 + η * w) (restore a n (Fin.tail b.1)),
   Fin.cons w (Fin.tail b.2))

theorem residual_bijective (n : ℕ) (a η : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Bijective (residual (n := n) a η δ) := by
  have right : Function.RightInverse (reconstruct a η δ) (residual (n := n) a η δ) := by
    intro b
    apply Prod.ext
    · simp [residual, reconstruct, strong_restore, head_restore, first]
      convert Fin.cons_self_tail b.1 using 2
      ring
    · simp only [residual, reconstruct, Fin.cons_zero, Fin.tail_cons]
      convert Fin.cons_self_tail b.2 using 2
      field_simp
      ring
  have left : Function.LeftInverse (reconstruct a η δ) (residual (n := n) a η δ) := by
    intro x
    have weak : ((residual a η δ x).2 0 + η * first a (n + 1) (residual a η δ x).1) / δ =
        x.2 0 := by rw [← weak_equation, mul_div_cancel_left₀ _ hδ]
    dsimp only [reconstruct]
    rw [weak, strong_readout, sub_add_cancel]
    simp [residual, restore_strong]
  exact ⟨left.injective, right.surjective⟩

/-- On the mixed trial state the entire forcing is δ on the first coarse coordinate. -/
def mixed (n : ℕ) (η : ℝ) : Pair n := (Fin.cons η 0, Fin.cons 1 0)

private theorem cons_zeros (n : ℕ) : (Fin.cons 0 0 : Channel (n + 1)) = 0 :=
  Fin.cons_self_tail (0 : Channel (n + 1))

private theorem strong_zero (a : ℝ) (n : ℕ) : strong a n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh : head n 0 = 0 := by cases n <;> rfl
    change (Fin.cons (0 - a * head n 0) (strong a n 0) : Channel (n + 1)) = 0
    simp [hh, ih, cons_zeros]

theorem mixed_residual (n : ℕ) (a η δ : ℝ) :
    residual a η δ (mixed n η) = (0, Fin.cons δ 0) := by
  have hh : head n 0 = 0 := by cases n <;> rfl
  simp [residual, mixed, hh, strong_zero, cons_zeros, pow_two]

theorem perturbed_hidden (n : ℕ) (a η θ : ℝ) :
    residual a η 0 (mixed n η) = 0 ∧ perturbed η 0 θ (mixed n η) = θ := by
  constructor
  · rw [mixed_residual, cons_zeros]
    rfl
  · simp [perturbed, target, mixed]

theorem endpoint_not_injective (n : ℕ) (a η : ℝ) :
    ¬ Function.Injective (residual (n := n) a η 0) := by
  intro injective
  have hh : head n 0 = 0 := by cases n <;> rfl
  have origin : residual a η 0 (0 : Pair n) = 0 := by
    change (Fin.cons (0 - a * head n 0 - η * 0) (strong a n 0),
      Fin.cons (-η * 0 + (η ^ 2 + 0) * 0) 0) = (0 : Pair n)
    simp [hh, strong_zero, cons_zeros]
  have clash := injective ((perturbed_hidden n a η 1).1.trans origin.symm)
  simpa [mixed] using congrArg (fun x : Pair n => x.2 0) clash

/-- Truncate the inverse row at a prefix of physical vertices. -/
def prefixRow (a : ℝ) : (k n : ℕ) → Channel n → ℝ
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | k + 1, n + 1, r => r 0 + a * prefixRow a k n (Fin.tail r)

theorem prefix_congr (a : ℝ) (k n : ℕ) {r s : Channel n}
    (same : ∀ i : Fin n, i.val < k → r i = s i) : prefixRow a k n r = prefixRow a k n s := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change r 0 + a * _ = s 0 + a * _
      rw [same 0 (Nat.zero_lt_succ k)]
      congr 1
      rw [ih (n := n) (r := Fin.tail r) (s := Fin.tail s) (fun i hi => same i.succ (Nat.succ_lt_succ hi))]

private theorem prefix_full (a : ℝ) (k n : ℕ) (covers : n ≤ k) (r : Channel n) :
    prefixRow a k n r = first a n r := by
  induction k generalizing n with
  | zero => cases n <;> simp_all [prefixRow, first]
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [prefixRow, first, ih n (Nat.le_of_succ_le_succ covers)]

def energy {n : ℕ} (r : Channel n) : ℝ := ∑ i, (r i) ^ 2

def pairEnergy {n : ℕ} (b : Pair n) : ℝ := energy b.1 + energy b.2

private theorem energy_nonneg {n : ℕ} (r : Channel n) : 0 ≤ energy r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem energy_succ {n : ℕ} (r : Channel (n + 1)) :
    energy r = (r 0) ^ 2 + energy (Fin.tail r) := Fin.sum_univ_succ _

private theorem energy_zero (n : ℕ) : energy (0 : Channel n) = 0 := by simp [energy]

/-- The mixed state has fixed size while its residual energy shrinks quadratically. -/
theorem mixed_energies (n : ℕ) (a η δ : ℝ) :
    pairEnergy (mixed n η) = 1 + η ^ 2 ∧
    pairEnergy (residual a η δ (mixed n η)) = δ ^ 2 := by
  rw [mixed_residual]
  have single (c : ℝ) : energy (Fin.cons c 0 : Channel (n + 1)) = c ^ 2 := by
    rw [energy_succ, Fin.cons_zero, Fin.tail_cons, energy_zero, add_zero]
  simp [pairEnergy, mixed, single, energy_zero, add_comm]

/-- At the endpoint a fixed nonzero perturbation defeats every finite squared gain,
even if a zero-preserving factor can read the entire residual. -/
theorem endpoint_no_gain (n : ℕ) (a η : ℝ) {θ : ℝ} (visible : θ ≠ 0)
    (W : Pair n → ℝ) (atZero : W 0 = 0) (g : ℝ) :
    ¬ ∀ x : Pair n, (perturbed η 0 θ x - W (residual a η 0 x)) ^ 2 ≤
      g * pairEnergy (residual a η 0 x) := by
  intro bounded
  obtain ⟨null, value⟩ := perturbed_hidden n a η θ
  have fail := bounded (mixed n η)
  rw [value, null, atZero, sub_zero] at fail
  change θ ^ 2 ≤ g * (energy (0 : Channel (n + 1)) + energy (0 : Channel (n + 1))) at fail
  simp only [energy_zero, add_zero, mul_zero] at fail
  exact (sq_pos_of_ne_zero visible).not_ge fail

private theorem first_sq (n : ℕ) (r : Channel n) : (first (1 / 2) n r) ^ 2 ≤ 4 / 3 * energy r := by
  induction n with
  | zero => simp [first, energy]
  | succ n ih =>
    rw [first, energy_succ]
    nlinarith [ih (Fin.tail r), sq_nonneg (r 0 - 3 / 2 * first (1 / 2) n (Fin.tail r))]

private theorem prefix_error (k n : ℕ) (r : Channel n) :
    (first (1 / 2) n r - prefixRow (1 / 2) k n r) ^ 2 ≤
      (4 / 3) * (1 / 4) ^ k * energy r := by
  induction k generalizing n with
  | zero => simpa [prefixRow] using first_sq n r
  | succ k ih =>
    cases n with
    | zero => simp [first, prefixRow, energy]
    | succ n =>
      calc
        _ = (1 / 4) * (first (1 / 2) n (Fin.tail r) - prefixRow (1 / 2) k n (Fin.tail r)) ^ 2 := by
          simp only [first, prefixRow]
          ring
        _ ≤ (1 / 4) * ((4 / 3) * (1 / 4) ^ k * energy (Fin.tail r)) := by
          gcongr
          exact ih n _
        _ = (4 / 3) * (1 / 4) ^ (k + 1) * energy (Fin.tail r) := by ring
        _ ≤ _ := by rw [energy_succ r]; gcongr; exact le_add_of_nonneg_left (sq_nonneg _)

/-- The retained row uses the first k strong residual coordinates and the first coarse one. -/
def predictor {n : ℕ} (k : ℕ) (b : Pair n) : ℝ := (3 / 2) * prefixRow (1 / 2) k (n + 1) b.1 + b.2 0

theorem uniform_squared_tail {n : ℕ} (k : ℕ) (δ : ℝ) (x : Pair n) :
    let b := residual (1 / 2) (1 / 2) δ x
    (target (1 / 2) δ x - predictor k b) ^ 2 ≤ 3 * (1 / 4) ^ k * pairEnergy b := by
  dsimp only
  rw [exact_factor (1 / 2)]
  let b := residual (1 / 2) (1 / 2) δ x
  change ((1 + 1 / 2) * first (1 / 2) (n + 1) b.1 + b.2 0 - predictor k b) ^ 2 ≤ _
  calc
    _ = (9 / 4) * (first (1 / 2) (n + 1) b.1 - prefixRow (1 / 2) k (n + 1) b.1) ^ 2 := by
      unfold predictor
      ring
    _ ≤ (9 / 4) * ((4 / 3) * (1 / 4) ^ k * energy b.1) := by
      gcongr
      exact prefix_error k _ _
    _ = 3 * (1 / 4) ^ k * energy b.1 := by ring
    _ ≤ _ := by
      change _ ≤ 3 * (1 / 4) ^ k * (energy b.1 + energy b.2)
      gcongr
      exact le_add_of_nonneg_right (energy_nonneg _)

theorem full_predictor {n : ℕ} (k : ℕ) (covers : n + 1 ≤ k) (δ : ℝ) (x : Pair n) :
    predictor k (residual (1 / 2) (1 / 2) δ x) = target (1 / 2) δ x := by
  rw [predictor, prefix_full _ _ _ covers, exact_factor (1 / 2)]
  ring

/-- Eleven retained vertices suffice at tolerance one thousandth, including δ = 0. -/
theorem ten_hop_tail {n : ℕ} (δ : ℝ) (x : Pair n) :
    let b := residual (1 / 2) (1 / 2) δ x
    (target (1 / 2) δ x - predictor 11 b) ^ 2 ≤ (1 / 1000000) * pairEnergy b := by
  apply (uniform_squared_tail 11 δ x).trans
  apply mul_le_mul_of_nonneg_right (by norm_num)
  exact add_nonneg (energy_nonneg _) (energy_nonneg _)

/-- A factor sees the first k vertices in both original residual channels. -/
def UsesPrefix {n : ℕ} (k : ℕ) (W : Pair n → ℝ) : Prop :=
  ∀ b c, (∀ i : Fin (n + 1), i.val < k → b.1 i = c.1 i ∧ b.2 i = c.2 i) → W b = W c

theorem predictor_usesPrefix (n k : ℕ) (positive : 0 < k) :
    UsesPrefix (n := n) k (predictor k) := by
  intro b c same
  unfold predictor
  rw [prefix_congr (1 / 2) k _ (fun i hi => (same i hi).1), (same 0 positive).2]

theorem perturbed_factor {n : ℕ} (a η θ : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (x : Pair n) :
    let b := residual a η δ x
    perturbed η δ θ x = (1 + η + θ * η / δ) * first a (n + 1) b.1 +
      (1 + θ / δ) * b.2 0 := by
  have w := (eq_div_iff hδ).mpr ((mul_comm _ _).trans (weak_equation a η δ x))
  dsimp only
  rw [perturbed, exact_factor a, w]
  ring

/-- The perturbed physical target still has uniformly bounded Euclidean row energy. -/
theorem perturbed_scale {n : ℕ} {δ : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1 / 2) (x : Pair n) :
    perturbed (1 / 2) δ (1 / 4) x = x.1 0 + (δ - 1 / 4) * x.2 0 ∧
    1 ≤ 1 + (δ - 1 / 4) ^ 2 ∧ 1 + (δ - 1 / 4) ^ 2 ≤ 17 / 16 := by
  refine ⟨by unfold perturbed target; ring, by nlinarith [sq_nonneg (δ - 1 / 4)], ?_⟩
  nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]

/-- The omitted unit strong residual at the last physical vertex. -/
def lastUnit : (n : ℕ) → Channel (n + 1)
  | 0 => fun _ => 1
  | n + 1 => Fin.cons 0 (lastUnit n)

private theorem lastUnit_before (n : ℕ) (i : Fin (n + 1)) (hi : i.val < n) :
    lastUnit n i = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [lastUnit]
    | succ i => simp [lastUnit, ih i (Nat.lt_of_succ_lt_succ hi)]

private theorem first_lastUnit (a : ℝ) (n : ℕ) :
    first a (n + 1) (lastUnit n) = a ^ n := by
  induction n with
  | zero => simp [first, lastUnit]
  | succ n ih =>
    change (lastUnit (n + 1)) 0 + a * first a (n + 1) (Fin.tail (lastUnit (n + 1))) = _
    simp [lastUnit, ih, pow_succ']

private theorem energy_lastUnit (n : ℕ) : energy (lastUnit n) = 1 := by
  induction n with
  | zero => simp [energy, lastUnit]
  | succ n ih => rw [energy_succ]; simp [lastUnit, ih]

/-- At δ = 2 raised to minus the vertex count, the last strong coefficient is
one quarter plus three times δ. Every proper prefix misses it, even for the best
choice of coefficients on that prefix. The witness has unit original energy. -/
theorem perturbed_prefix_obstruction (n k : ℕ) (proper : k ≤ n) (W : Pair n → ℝ)
    (supported : UsesPrefix k W) (linear_zero : W 0 = 0) :
    let δ : ℝ := (1 / 2) ^ (n + 1)
    ∃ x : Pair n, let b := residual (1 / 2) (1 / 2) δ x
      b = (lastUnit n, 0) ∧ pairEnergy b = 1 ∧
      perturbed (1 / 2) δ (1 / 4) x - W b = 1 / 4 + 3 * δ ∧
      1 / 4 < perturbed (1 / 2) δ (1 / 4) x - W b := by
  let δ : ℝ := (1 / 2) ^ (n + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let b : Pair n := (lastUnit n, 0)
  obtain ⟨x, hx⟩ := (residual_bijective n (1 / 2) (1 / 2) hδ.ne').surjective b
  have null : W b = 0 := by
    rw [← linear_zero]
    apply supported
    exact fun i hi => ⟨lastUnit_before n i (hi.trans_le proper), rfl⟩
  have value : perturbed (1 / 2) δ (1 / 4) x = 1 / 4 + 3 * δ := by
    rw [perturbed_factor (1 / 2) _ _ hδ.ne', hx]
    change (1 + 1 / 2 + (1 / 4) * (1 / 2) / δ) * first (1 / 2) (n + 1) (lastUnit n) +
      (1 + (1 / 4) / δ) * 0 = _
    rw [first_lastUnit, mul_zero, add_zero]
    have hp : (1 / 2 : ℝ) ^ n ≠ 0 := by positivity
    dsimp only [δ]
    rw [pow_succ]
    field_simp
    ring
  refine ⟨x, ?_⟩
  change residual (1 / 2) (1 / 2) δ x = b ∧ _
  rw [hx]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change energy (lastUnit n) + energy (0 : Channel (n + 1)) = 1
    rw [energy_lastUnit]
    simp [energy]
  · rw [null, sub_zero, value]
  · rw [null, sub_zero, value]
    linarith

namespace TwoVertex

abbrev Plane := ℝ × ℝ
private abbrev fstRow := LinearMap.fst ℝ ℝ ℝ
private abbrev sndRow := LinearMap.snd ℝ ℝ ℝ

/-- The stable two-vertex shift and its explicit back substitution. -/
def G : Plane ≃ₗ[ℝ] Plane where
  toLinearMap := (fstRow - (1 / 2 : ℝ) • sndRow).prod sndRow
  invFun y := (y.1 + (1 / 2) * y.2, y.2)
  left_inv x := by
    change (x.1 - 1 / 2 * x.2 + 1 / 2 * x.2, x.2) = x
    rw [sub_add_cancel]
  right_inv y := by
    change (y.1 + 1 / 2 * y.2 - 1 / 2 * y.2, y.2) = y
    rw [add_sub_cancel_right]

private abbrev Q := ((1 / 2 : ℝ) • sndRow).prod (0 : Plane →ₗ[ℝ] ℝ)
private abbrev coupling := ((1 / 2 : ℝ) • fstRow).prod (0 : Plane →ₗ[ℝ] ℝ)
private abbrev coarse := ((1 / 4 : ℝ) • fstRow).prod sndRow
private abbrev theta := (-1 / 2 : ℝ) • fstRow

/-- Read the two strong and two coarse coordinates in their physical order. -/
def coordinates (x : Pair 1) : Plane × Plane := ((x.1 0, x.1 1), (x.2 0, x.2 1))

theorem original_agrees (x : Pair 1) :
    (block G coupling coupling coarse).original (coordinates x) =
      coordinates (residual (1 / 2) (1 / 2) 0 x) := by
  apply Prod.ext <;> apply Prod.ext
  · change x.1 0 - 1 / 2 * x.1 1 + -(1 / 2 * x.2 0) = _
    change _ = x.1 0 - 1 / 2 * x.1 1 - 1 / 2 * x.2 0
    ring
  · change x.1 1 + -0 = x.1 1 - 1 / 2 * 0
    ring
  · change -(1 / 2 * x.1 0) + 1 / 4 * x.2 0 = -(1 / 2) * x.1 0 + ((1 / 2) ^ 2 + 0) * x.2 0
    ring
  · change -0 + x.2 1 = x.2 1
    ring

private theorem target_agrees (x : Pair 1) :
    (fstRow.coprod theta) (coordinates x) = target (1 / 2) 0 x := by
  change x.1 0 + (-1 / 2) * x.2 0 = x.1 0 + (0 - 1 / 2) * x.2 0
  ring

private theorem solve : G.toLinearMap.comp coupling = coupling := by
  apply LinearMap.ext
  intro z
  change (1 / 2 * z.1 - 1 / 2 * 0, (0 : ℝ)) = _
  simp

/-- The coarse Schur map retains precisely the second coordinate, killing the first. -/
theorem schur_apply (v : Plane) : (coarse - coupling.comp coupling) v = (0, v.2) := by
  apply Prod.ext
  · change 1 / 4 * v.1 - 1 / 2 * (1 / 2 * v.1) = 0
    ring
  · change v.2 - 0 = v.2
    ring

private theorem cancel : theta + fstRow.comp coupling = fstRow.comp (coarse - coupling.comp coupling) := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply, schur_apply]
  change (-1 / 2) * v.1 + 1 / 2 * v.1 = 0
  ring

theorem factor_replay (x : Pair 1) :
    factor G coupling fstRow fstRow (coordinates (residual (1 / 2) (1 / 2) 0 x)) =
      target (1 / 2) 0 x := by
  have h := LinearMap.congr_fun
    (block_factor G coupling coupling coarse fstRow theta fstRow coupling solve cancel) (coordinates x)
  change factor G coupling fstRow fstRow ((block G coupling coupling coarse).original _) = _ at h
  rwa [original_agrees, target_agrees] at h

/-- The retained Schur coordinate makes a nonzero contribution to the target. -/
theorem retained_schur_replay :
    let x : Pair 1 := (0, Fin.cons 0 (fun _ => 1))
    let b := residual (1 / 2) (1 / 2) 0 x
    factor G coupling fstRow (fstRow + sndRow) (coordinates b) = 1 := by
  have cancellation : theta + sndRow + fstRow.comp coupling =
      (fstRow + sndRow).comp (coarse - coupling.comp coupling) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply, schur_apply]
    change (-1 / 2) * v.1 + v.2 + 1 / 2 * v.1 = 0 + v.2
    ring
  let x : Pair 1 := (0, Fin.cons 0 (fun _ => 1))
  have replay := LinearMap.congr_fun
    (block_factor G coupling coupling coarse fstRow (theta + sndRow) (fstRow + sndRow)
      coupling solve cancellation) (coordinates x)
  change factor G coupling fstRow (fstRow + sndRow)
    ((block G coupling coupling coarse).original (coordinates x)) = _ at replay
  rw [original_agrees] at replay
  refine replay.trans ?_
  change (0 : ℝ) + ((-1 / 2) * 0 + 1) = 1
  norm_num

private def size (b : Plane × Plane) : ℝ :=
  Real.sqrt (b.1.1 ^ 2 + b.1.2 ^ 2 + (b.2.1 ^ 2 + b.2.2 ^ 2))

private theorem size_agrees (b : Pair 1) : size (coordinates b) = Real.sqrt (pairEnergy b) := by
  have twice (r : Channel 2) : energy r = (r 0) ^ 2 + (r 1) ^ 2 := by
    rw [energy_succ, energy_succ]
    simp [Fin.tail, energy]
  simp [size, coordinates, pairEnergy, twice]

/-- Apply the general geometric theorem to the same residual as the path predictor.
The strong norm is the maximum norm and the original residual norm is Euclidean. -/
theorem tail_replay (x : Pair 1) :
    let b := residual (1 / 2) (1 / 2) 0 x
    ‖target (1 / 2) 0 x - predictor 1 b‖ ≤ (3 / 2) * Real.sqrt (pairEnergy b) := by
  have strongEq : G.toLinearMap = LinearMap.id - Q := by
    apply LinearMap.ext
    intro u
    apply Prod.ext
    · rfl
    · change u.2 = u.2 - 0
      simp
  have contract (u : Plane) : ‖Q u‖ ≤ (1 / 2) * ‖u‖ := by
    change max ‖(1 / 2 : ℝ) * u.2‖ ‖(0 : ℝ)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_zero,
      max_eq_left (by positivity)]
    gcongr
    exact norm_snd_le u
  have row (u : Plane) : ‖(fstRow + fstRow.comp coupling) u‖ ≤ (3 / 2) * ‖u‖ := by
    change ‖u.1 + (1 / 2) * u.1‖ ≤ _
    rw [show u.1 + (1 / 2) * u.1 = (3 / 2) * u.1 by ring, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    gcongr
    exact norm_fst_le u
  have selector (b : Plane × Plane) : ‖b.1‖ ≤ 1 * size b := by
    rw [one_mul, Prod.norm_def, max_le_iff]
    constructor <;> apply Real.le_sqrt_of_sq_le <;> rw [Real.norm_eq_abs, sq_abs] <;>
      nlinarith [sq_nonneg b.1.1, sq_nonneg b.1.2, sq_nonneg b.2.1, sq_nonneg b.2.2]
  have bound := block_geometric_tail G coupling coupling coarse fstRow theta fstRow coupling
    solve cancel Q strongEq (by norm_num) (by norm_num) contract (by norm_num) row size selector 1
    (coordinates x)
  dsimp only at bound ⊢
  rw [original_agrees, target_agrees, size_agrees] at bound
  have approx (b : Pair 1) : (fstRow + fstRow.comp coupling) (geometric Q 1 (coordinates b).1) +
      fstRow (coordinates b).2 = predictor 1 b := by
    simp only [geometric, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_zero, add_zero]
    change b.1 0 + (1 / 2) * b.1 0 + b.2 0 = (3 / 2) * (b.1 0 + (1 / 2) * 0) + b.2 0
    ring
  rw [approx] at bound
  norm_num at bound ⊢
  exact bound

/-- The one-term truncation has an actual error of three quarters on this fixture. -/
theorem nonzero_truncation :
    let x : Pair 1 := (Fin.cons (1 / 2) (fun _ => 1), 0)
    let b := residual (1 / 2) (1 / 2) 0 x
    (coarse - coupling.comp coupling) (1, 0) = 0 ∧
    factor G coupling fstRow fstRow (coordinates b) = target (1 / 2) 0 x ∧
    coordinates b = ((0, 1), (-1 / 4, 0)) ∧
    target (1 / 2) 0 x = 1 / 2 ∧ predictor 1 b = -1 / 4 ∧
    ‖target (1 / 2) 0 x - predictor 1 b‖ = 3 / 4 ∧
    ‖target (1 / 2) 0 x - predictor 1 b‖ ≤ (3 / 2) * Real.sqrt (pairEnergy b) := by
  dsimp only
  refine ⟨schur_apply _, factor_replay _, ?_, ?_, ?_, ?_, tail_replay _⟩ <;>
    norm_num [coordinates, target, predictor, prefixRow, residual, head, strong, Fin.tail,
      Real.norm_eq_abs]

end TwoVertex

end

end Max.WeakBlockTarget.CoupledPath

/-- info: 'Max.WeakBlockTarget.CoupledPath.residual_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.CoupledPath.residual_bijective

/-- info: 'Max.WeakBlockTarget.CoupledPath.endpoint_no_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.CoupledPath.endpoint_no_gain

/-- info: 'Max.WeakBlockTarget.CoupledPath.ten_hop_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.CoupledPath.ten_hop_tail

/-- info: 'Max.WeakBlockTarget.CoupledPath.perturbed_prefix_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.CoupledPath.perturbed_prefix_obstruction

/-- info: 'Max.WeakBlockTarget.CoupledPath.TwoVertex.factor_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.CoupledPath.TwoVertex.factor_replay

/-- info: 'Max.WeakBlockTarget.CoupledPath.TwoVertex.retained_schur_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.CoupledPath.TwoVertex.retained_schur_replay

/-- info: 'Max.WeakBlockTarget.CoupledPath.TwoVertex.tail_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.CoupledPath.TwoVertex.tail_replay

/-- info: 'Max.WeakBlockTarget.CoupledPath.TwoVertex.nonzero_truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WeakBlockTarget.CoupledPath.TwoVertex.nonzero_truncation
