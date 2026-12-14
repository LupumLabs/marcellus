import Max.BackwardEuler.BathReturnCalibration

/-! # Fresh bath calibration with a correlated feed

`SameFresh` calibrates signed exterior-input columns and joint output covariance for every
diagonal setting of the named bath variances. Its remaining freedom consists of independent bath
input signs. When an upstream stage supplies correlated centered inputs, its covariance
is in a fixed signed basis shared with the wire. Reversing a coupling while holding this
feed fixed can change an exterior variance. Reversing both the coupling and the feed
coordinates leaves every output covariance unchanged.

We compare full joint outputs for a lossless device, and more generally observations with
a left inverse on the bath columns. Pairwise sign comparisons suffice exactly when they
connect the endpoints of every nonzero covariance entry. The matrix identities apply to
arbitrary rational matrices. The example uses a positive definite covariance produced by
a lossless mixer from independent centered inputs of variances one and two.
-/

namespace Max.BathCovarianceComposition

open Matrix BathReturnCalibration
open scoped BigOperators

set_option autoImplicit false

variable {B E O : Type*}

/-- Centered covariance propagated by the specified linear observation. -/
def transportCov [Fintype B] (T : Matrix O B ℚ) (C : Matrix B B ℚ) : Matrix O O ℚ :=
  T * C * T.transpose

/-- A feed propagated through two stages is the covariance of their composite. -/
theorem transportCov_comp {I : Type*} [Fintype I] [Fintype B]
    (T : Matrix O B ℚ) (R : Matrix B I ℚ) (C : Matrix I I ℚ) :
    transportCov T (transportCov R C) = transportCov (T * R) C := by
  simp only [transportCov, transpose_mul, Matrix.mul_assoc]

/-- The observed columns when the exterior input is quiescent and all outputs are read. -/
def bathColumns (U : Device E B) : Matrix (E ⊕ B) B ℚ := fun i b => U i (.inr b)

/-- Covariance of all outputs in an experiment with input covariance `C`. -/
def outputCov [Fintype B] (U : Device E B) (C : Matrix B B ℚ) : Matrix (E ⊕ B) (E ⊕ B) ℚ :=
  transportCov (bathColumns U) C

theorem outputCov_diagonal [Fintype B] [DecidableEq B] (U : Device E B) (θ : B → ℚ) :
    outputCov U (diagonal θ) = freshCov U θ := by
  ext i j
  change (∑ b, (bathColumns U * diagonal θ) i b * U j (.inr b)) =
    ∑ b, θ b * (U i (.inr b) * U j (.inr b))
  simp only [mul_diagonal, bathColumns]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Covariance in coordinates with the indicated bath signs reversed. -/
def signedCov (s : B → Bool) (C : Matrix B B ℚ) : Matrix B B ℚ :=
  fun i j => (polarity (s i) * polarity (s j)) * C i j

theorem signs_mul_cov [Fintype B] [DecidableEq B] (s : B → Bool) (C : Matrix B B ℚ) :
    signs s * C * signs s = signedCov s C := by
  ext i j
  simp only [signs, mul_diagonal, diagonal_mul, signedCov]
  ring

theorem signedCov_twice (s : B → Bool) (C : Matrix B B ℚ) :
    signedCov s (signedCov s C) = C := by
  ext i j
  cases hi : s i <;> cases hj : s j <;> simp [signedCov, hi, hj, polarity]

@[simp] theorem signedCov_false (C : Matrix B B ℚ) : signedCov (fun _ => false) C = C := by
  ext i j
  simp [signedCov, polarity]

theorem bathColumns_prepare [Fintype B] [DecidableEq B] (U : Device E B) (s : B → Bool) :
    bathColumns (prepare U (signs s)) = bathColumns U * signs s := by
  ext i j
  simpa only [bathColumns, signs, mul_diagonal] using prepare_signs_inr U s i j

/-- Reorienting the coupling alone applies the relative signs to the input covariance. -/
theorem outputCov_prepare [Fintype B] [DecidableEq B] (U : Device E B) (s : B → Bool)
    (C : Matrix B B ℚ) : outputCov (prepare U (signs s)) C = outputCov U (signedCov s C) := by
  unfold outputCov transportCov
  rw [bathColumns_prepare, ← signs_mul_cov, transpose_mul,
    show (signs s).transpose = signs s from diagonal_transpose _]
  simp only [Matrix.mul_assoc]

/-- A simultaneous basis change of feed and coupling preserves every output entry. -/
theorem outputCov_reencode [Fintype B] [DecidableEq B] (U : Device E B) (s : B → Bool)
    (C : Matrix B B ℚ) : outputCov (prepare U (signs s)) (signedCov s C) = outputCov U C := by
  rw [outputCov_prepare, signedCov_twice]

/-- Recover the input covariance from observations admitting the stated left inverse. -/
theorem transportCov_injective [Fintype B] [DecidableEq B] [Fintype O]
    (T : Matrix O B ℚ) (L : Matrix B O ℚ) (recovers : L * T = 1) :
    Function.Injective (transportCov T) := by
  have tr : T.transpose * L.transpose = 1 := by
    rw [← transpose_mul, recovers, transpose_one]
  have undo (C : Matrix B B ℚ) : L * transportCov T C * L.transpose = C := calc
    _ = (L * T) * C * (T.transpose * L.transpose) := by
      simp only [transportCov, Matrix.mul_assoc]
    _ = C := by rw [recovers, tr, one_mul, mul_one]
  intro C D h
  rw [← undo C, ← undo D, h]

theorem bathColumns_isometry [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (lossless : U.transpose * U = 1) :
    (bathColumns U).transpose * bathColumns U = 1 := by
  ext i j
  change (U.transpose * U) (.inr i) (.inr j) = _
  rw [lossless]
  simp only [one_apply, Sum.inr.injEq]

/-- Agreement on the relative sign of each indicated pair of named inputs. -/
def PairAgreement (R : B → B → Prop) (s t : B → Bool) : Prop :=
  ∀ i j, R i j → (s i ^^ s j) = (t i ^^ t j)

private theorem polarity_pair (a b c d : Bool) :
    polarity a * polarity b = polarity c * polarity d ↔ (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem discrepancy (a b c d : Bool) :
    (a ^^ b) = (c ^^ d) ↔ (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem signedCov_eq_iff (C : Matrix B B ℚ) (s t : B → Bool) :
    signedCov s C = signedCov t C ↔ PairAgreement (fun i j => C i j ≠ 0) s t := by
  constructor
  · intro h i j active
    exact (polarity_pair ..).mp ((mul_left_inj' active).mp (congrFun (congrFun h i) j))
  · intro h
    ext i j
    by_cases zero : C i j = 0
    · simp [signedCov, zero]
    · exact congrArg (· * C i j) ((polarity_pair ..).mpr (h i j zero))

/-- Agreement on the support suffices for any selection or linear combination of outputs. -/
theorem observed_eq_of_agreement [Fintype B] (T : Matrix O B ℚ) (C : Matrix B B ℚ)
    (s t : B → Bool) (agree : PairAgreement (fun i j => C i j ≠ 0) s t) :
    transportCov T (signedCov s C) = transportCov T (signedCov t C) :=
  congrArg (transportCov T) ((signedCov_eq_iff C s t).mpr agree)

/-- A left inverse on the observed columns makes the same condition necessary. -/
theorem observed_eq_iff [Fintype B] [DecidableEq B] [Fintype O] (T : Matrix O B ℚ)
    (L : Matrix B O ℚ) (recovers : L * T = 1) (C : Matrix B B ℚ) (s t : B → Bool) :
    transportCov T (signedCov s C) = transportCov T (signedCov t C) ↔
      PairAgreement (fun i j => C i j ≠ 0) s t :=
  (transportCov_injective T L recovers).eq_iff.trans (signedCov_eq_iff C s t)

private theorem path_discrepancy {R : B → B → Prop} {s t : B → Bool}
    (agree : PairAgreement R s t) {i j : B} (path : Relation.EqvGen R i j) :
    (s i ^^ t i) = (s j ^^ t j) := by
  induction path with
  | rel i j h => exact (discrepancy ..).mp (agree i j h)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section Lossless

variable [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
  (U : Device E B) (lossless : U.transpose * U = 1)

include lossless

/-- A lossless device's full joint covariance detects exactly the relative signs
on the nonzero entries of a common feed registered in a fixed basis. -/
theorem outputCov_eq_iff (C : Matrix B B ℚ) (s t : B → Bool) :
    outputCov (prepare U (signs s)) C = outputCov (prepare U (signs t)) C ↔
      PairAgreement (fun i j => C i j ≠ 0) s t := by
  rw [outputCov_prepare, outputCov_prepare]
  exact observed_eq_iff _ _ (bathColumns_isometry U lossless) C s t

/-- With no extra comparisons, fresh calibration determines joint output covariance
for this fixed feed if and only if the feed is diagonal in the registered basis. -/
theorem fresh_identifies_iff_diagonal (C : Matrix B B ℚ) :
    (∀ V, SameFresh U V → outputCov V C = outputCov U C) ↔
      ∀ i j, i ≠ j → C i j = 0 := by
  constructor
  · intro complete i j distinct
    by_contra active
    let s (k : B) := decide (k = i)
    have changed := complete (prepare U (signs s)) ((sameFresh_iff ..).mpr ⟨s, rfl⟩)
    have unchanged : outputCov (prepare U (signs (fun _ => false))) C = outputCov U C := by
      rw [outputCov_prepare, signedCov_false]
    have parity := (outputCov_eq_iff U lossless C s (fun _ => false)).mp
      (changed.trans unchanged.symm) i j active
    simp [s, distinct.symm] at parity
  · intro diagonalFeed V same
    obtain ⟨s, rfl⟩ := (sameFresh_iff ..).mp same
    rw [outputCov_prepare]
    apply congrArg (outputCov U)
    ext i j
    by_cases h : i = j
    · subst j
      cases hi : s i <;> simp [signedCov, hi, polarity]
    · simp [signedCov, diagonalFeed i j h]

/-- Relative-sign readings on a graph determine the composed covariance exactly
when every active pair is joined by a path of readings. An unjoined pair has
a concrete ambiguity: reverse precisely one connected component. -/
theorem comparisons_suffice_iff (R : B → B → Prop) (C : Matrix B B ℚ) :
    (∀ s t : B → Bool, PairAgreement R s t →
      outputCov (prepare U (signs s)) C = outputCov (prepare U (signs t)) C) ↔
      ∀ i j, C i j ≠ 0 → Relation.EqvGen R i j := by
  constructor
  · intro complete i j active
    classical
    let s (b : B) := decide (Relation.EqvGen R i b)
    let t (_ : B) := false
    have agree : PairAgreement R s t := by
      intro k l edge
      have step := Relation.EqvGen.rel k l edge
      have reach : Relation.EqvGen R i k ↔ Relation.EqvGen R i l :=
        ⟨fun p => .trans _ _ _ p step, fun p => .trans _ _ _ p (.symm _ _ step)⟩
      simp [s, t, reach]
    have parity := (outputCov_eq_iff U lossless C s t).mp (complete s t agree) i j active
    have same := (discrepancy ..).mp parity
    simpa [s, t, Relation.EqvGen.refl i] using same.symm
  · intro covered s t agree
    apply (outputCov_eq_iff U lossless C s t).mpr
    intro i j active
    exact (discrepancy ..).mpr (path_discrepancy agree (covered i j active))

/-- A full-support rank-one centered feed recovers all bath orientations relative to
one reference. The common sign reversal is invisible to covariance. -/
theorem rankOne_eq_iff (v : B → ℚ) (support : ∀ i, v i ≠ 0) (root : B) (s t : B → Bool) :
    outputCov (prepare U (signs s)) (fun i j => v i * v j) =
      outputCov (prepare U (signs t)) (fun i j => v i * v j) ↔
      ∀ i, (s i ^^ t i) = (s root ^^ t root) := by
  rw [outputCov_eq_iff U lossless]
  constructor
  · intro agree i
    exact (discrepancy ..).mp (agree i root (mul_ne_zero (support _) (support _)))
  · intro h i j _
    exact (discrepancy ..).mpr ((h i).trans (h j).symm)

end Lossless

namespace Control

open TwoBathCovariance (Mode Block Full)

/-- A lossless upstream mixer acts on two independent centered input modes. -/
def mixer : Block ℚ := !![3/5, -4/5; 4/5, 3/5]

def feed : Block ℚ := transportCov mixer (diagonal ![1, 2])

/-- The bath-to-exterior block recombines both upstream outputs. -/
def receiver : Full ℚ := fromBlocks 0 mixer.transpose mixer 0

def flipSecond : Mode → Bool := ![false, true]

def reversed : Full ℚ := prepare receiver (signs flipSecond)

/-- Both locally calibrated receivers are lossless. The same physically generated
positive definite feed changes even the variance of one exterior output. -/
theorem correlated_cascade :
    mixer.transpose * mixer = 1 ∧ receiver.transpose * receiver = 1 ∧
    reversed.transpose * reversed = 1 ∧ SameFresh receiver reversed ∧
    feed 0 1 = -12/25 ∧
    outputCov receiver feed (.inl 1) (.inl 1) = 2 ∧
    outputCov reversed feed (.inl 1) (.inl 1) = 674/625 := by
  have lossless : receiver.transpose * receiver = 1 := by decide +kernel
  exact ⟨by decide +kernel, lossless, prepare_signs_lossless receiver flipSecond lossless,
    (sameFresh_iff ..).mpr ⟨flipSecond, rfl⟩, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- Reading just the first named input ignores the changed cross entry. -/
theorem one_mode_hides_cross :
    signedCov flipSecond feed ≠ feed ∧
      transportCov (!![1, 0] : Matrix (Fin 1) Mode ℚ) (signedCov flipSecond feed) =
        transportCov (!![1, 0] : Matrix (Fin 1) Mode ℚ) feed := by decide +kernel

end Control

/--
info: 'Max.BathCovarianceComposition.fresh_identifies_iff_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fresh_identifies_iff_diagonal

/--
info: 'Max.BathCovarianceComposition.comparisons_suffice_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms comparisons_suffice_iff

/--
info: 'Max.BathCovarianceComposition.rankOne_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rankOne_eq_iff

/--
info: 'Max.BathCovarianceComposition.Control.correlated_cascade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Control.correlated_cascade

end Max.BathCovarianceComposition
