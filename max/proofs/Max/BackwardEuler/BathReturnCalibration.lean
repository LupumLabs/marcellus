import Max.BackwardEuler.TwoBathCovariance
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Fresh bath calibration and coherent returns

A fresh pass records every signed exterior-input column and the centered joint
output covariance for diagonal named bath variances. In real rational
coordinates, these measurements determine each bath-input column up to one
orientation sign. For the existing two-bath model, invertible coupling and
distinct nonnegative temperatures let the signed frame and exterior covariance
certify the same equivalence.

A second experiment starts with one coherent exterior pulse and quiescent baths.
The return connector sends outgoing waves back into the same device. Its signed
orientation is part of the experiment. The second-pass exterior matrix yields a
rational inverse for the return map under two coupling hypotheses. A suitable
single pulse recovers all of the discrete signs. Directed delay lines exhibit
arbitrarily late first signed discrepancies as bath dimension increases.
-/

namespace Max.BathReturnCalibration

open Matrix
open scoped BigOperators
set_option autoImplicit false

abbrev Device (E B : Type*) := Matrix (E ⊕ B) (E ⊕ B) ℚ

variable {E B : Type*}

/-- Signed orientation of a named real incoming bath mode. -/
def polarity (reversed : Bool) : ℚ := if reversed then -1 else 1

def signs [DecidableEq B] (s : B → Bool) : Matrix B B ℚ := diagonal (fun b => polarity (s b))

/-- Prepare the incoming bath by `R`, passing the exterior input unchanged. -/
def prepare [Fintype B] (U : Device E B) (R : Matrix B B ℚ) : Device E B :=
  fromBlocks U.toBlocks₁₁ (U.toBlocks₁₂*R) U.toBlocks₂₁ (U.toBlocks₂₂*R)

theorem prepare_matrix [Fintype E] [DecidableEq E] [Fintype B]
    (U : Device E B) (R : Matrix B B ℚ) :
    prepare U R = U * fromBlocks (1 : Matrix E E ℚ) 0 0 R := by
  conv_rhs => lhs; rw [← fromBlocks_toBlocks U]
  simp [prepare, fromBlocks_multiply]

theorem prepare_assoc [Fintype B] (U : Device E B) (P R : Matrix B B ℚ) :
    prepare (prepare U P) R = prepare U (P*R) := by
  simp [prepare, Matrix.mul_assoc]

theorem prepare_one [Fintype B] [DecidableEq B] (U : Device E B) :
    prepare U 1 = U := by simp [prepare, fromBlocks_toBlocks]

theorem signs_square [Fintype B] [DecidableEq B] (s : B → Bool) : signs s * signs s = 1 := by
  ext i j
  by_cases eq : i=j
  · subst j
    cases h : s i <;> simp [signs, polarity, mul_apply, diagonal_apply, h]
  · simp [signs, mul_apply, diagonal_apply, eq, one_apply]

theorem signs_orthogonal [Fintype B] [DecidableEq B] (s : B → Bool) :
    (signs s).transpose * signs s = 1 := by
  simpa only [signs, diagonal_transpose] using signs_square s

theorem prepare_signs_lossless [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (s : B → Bool) (lossless : U.transpose * U = 1) :
    (prepare U (signs s)).transpose * prepare U (signs s) = 1 := by
  rw [prepare_matrix]
  exact (TwoBathCovariance.rotate_frame U _ lossless (signs_orthogonal s)).1

theorem prepare_inl [Fintype B] (U : Device E B) (R : Matrix B B ℚ) (i : E ⊕ B) (j : E) :
    prepare U R i (.inl j) = U i (.inl j) := by cases i <;> rfl

theorem prepare_signs_inr [Fintype B] [DecidableEq B] (U : Device E B) (s : B → Bool)
    (i : E ⊕ B) (b : B) : prepare U (signs s) i (.inr b) = U i (.inr b)*polarity (s b) := by
  cases i <;> simp [prepare, signs, toBlocks₁₂, toBlocks₂₂]

/-- Full joint covariance on exterior and bath outputs of a single fresh
experiment. The bath inputs are centered and have diagonal covariance `θ`. -/
def freshCov [Fintype B] (U : Device E B) (θ : B → ℚ) : Matrix (E ⊕ B) (E ⊕ B) ℚ :=
  fun i j => ∑ b, θ b * (U i (.inr b)*U j (.inr b))

/-- The receipt includes each signed deterministic exterior-input column and
the joint output covariance for every nonnegative setting of the named bath variances. -/
def SameFresh [Fintype B] (U V : Device E B) : Prop :=
  (∀ i j, V i (.inl j) = U i (.inl j)) ∧
  ∀ θ : B → ℚ, (∀ b, 0 ≤ θ b) → freshCov V θ = freshCov U θ

private theorem equal_outer_sign {I : Type*} (x y : I → ℚ) (outer : ∀ i j, y i*y j = x i*x j) :
    ∃ s : Bool, ∀ i, y i = x i*polarity s := by
  by_cases nz : ∃ j, x j ≠ 0
  · obtain ⟨p, hp⟩ := nz
    have diag : (y p)^2 = (x p)^2 := by simpa only [pow_two] using outer p p
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp diag with same | neg
    · refine ⟨false, fun i => ?_⟩
      have pair := outer i p
      rw [same] at pair
      simpa [polarity] using (mul_left_inj' hp).mp pair
    · refine ⟨true, fun i => ?_⟩
      have pair := outer i p
      rw [neg] at pair
      simp only [polarity, if_true, mul_neg_one]
      apply (mul_left_inj' hp).mp
      linear_combination -pair
  · push Not at nz
    refine ⟨false, fun i => ?_⟩
    have sq := outer i i
    rw [nz i] at sq ⊢
    nlinarith

/-- Fresh diagonal-bath calibration determines each bath-input column exactly up
to an independent sign. This statement includes zero columns. -/
theorem sameFresh_iff [Fintype B] [DecidableEq B] (U V : Device E B) :
    SameFresh U V ↔ ∃ s : B → Bool, V = prepare U (signs s) := by
  constructor
  · rintro ⟨extcols, cov⟩
    have outer (b : B) (i j : E ⊕ B) : V i (.inr b)*V j (.inr b) = U i (.inr b)*U j (.inr b) := by
      let θ (k : B) : ℚ := if k=b then 1 else 0
      have h := congrFun (congrFun (cov θ (fun k => by dsimp [θ]; split <;> norm_num)) i) j
      simpa [freshCov, θ, ite_mul] using h
    choose s hs using fun b => equal_outer_sign (fun i => U i (.inr b)) (fun i => V i (.inr b)) (outer b)
    refine ⟨s, ?_⟩
    ext i j
    cases j with
    | inl j => simpa only [prepare_inl] using extcols i j
    | inr b => simpa only [prepare_signs_inr] using hs b i
  · rintro ⟨s, rfl⟩
    refine ⟨prepare_inl U _, fun θ _ => ?_⟩
    ext i j
    apply Finset.sum_congr rfl
    intro b _
    simp only [prepare_signs_inr]
    cases h : s b <;> simp [polarity]

/-- A simultaneous transport of the incoming bath coordinates and its wire
preserves the entire transition. The output coordinates remain shared. -/
theorem transport_return [Fintype B] [DecidableEq B] (U : Device E B) (s : B → Bool)
    (R : Matrix B B ℚ) : prepare (prepare U (signs s)) (signs s * R) = prepare U R := by
  rw [prepare_assoc, ← Matrix.mul_assoc, signs_square, one_mul]

/-- Exterior amplitude with a coherent exterior pulse at the first pass and zero
initial bath amplitude. The same device and connector are reused at every tick.
The exterior outgoing amplitude is returned unchanged. -/
def echo [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (R : Matrix B B ℚ) (n : ℕ) : Matrix E E ℚ :=
  toBlocks₁₁ ((prepare U R)^n)

/-- At the second pass the same original exterior excitation reaches the readout
through the direct exterior arm and the bath return arm. -/
theorem echo_two [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (R : Matrix B B ℚ) :
    echo U R 2 = U.toBlocks₁₁*U.toBlocks₁₁ + (U.toBlocks₁₂ * R)*U.toBlocks₂₁ := by
  simp [echo, pow_two, prepare, fromBlocks_multiply]

/-- On any coupling, the two-pass response sees the return map between the
bath output reached by the external columns and the bath input seen by the external rows. -/
theorem echo_two_iff [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (P R S : Matrix B B ℚ) :
    echo (prepare U P) S 2 = echo U R 2 ↔
      (U.toBlocks₁₂*(P*S))*U.toBlocks₂₁ = (U.toBlocks₁₂*R)*U.toBlocks₂₁ := by
  simp [echo_two, prepare, Matrix.mul_assoc]

/-- Decode a signed bath return from the measured exterior two-pass amplitude
matrix. Subtract the direct arm before applying the two coupling inverses. -/
def recoverReturn [Fintype E] (U : Device E B) (L : Matrix B E ℚ) (D : Matrix E B ℚ)
    (M : Matrix E E ℚ) : Matrix B B ℚ := (L*(M-U.toBlocks₁₁*U.toBlocks₁₁))*D

theorem recoverReturn_echo [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (R : Matrix B B ℚ) (L : Matrix B E ℚ) (D : Matrix E B ℚ)
    (left : L * U.toBlocks₁₂ = 1) (right : U.toBlocks₂₁ * D = 1) :
    recoverReturn U L D (echo U R 2) = R := by
  rw [recoverReturn, echo_two, add_sub_cancel_left]
  calc
    _ = ((L*U.toBlocks₁₂)*R)*(U.toBlocks₂₁*D) := by simp only [Matrix.mul_assoc]
    _ = R := by rw [left, right, one_mul, mul_one]

theorem second_echo_iff [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (P R S : Matrix B B ℚ) (L : Matrix B E ℚ) (D : Matrix E B ℚ)
    (left : L * U.toBlocks₁₂ = 1) (right : U.toBlocks₂₁ * D = 1) :
    echo (prepare U P) S 2 = echo U R 2 ↔ P*S = R := by
  have joined : echo (prepare U P) S 2 = echo U (P*S) 2 := by
    simp only [echo, prepare_assoc]
  constructor
  · intro same
    have eq := congrArg (recoverReturn U L D) (joined.symm.trans same)
    simpa only [recoverReturn_echo U _ L D left right] using eq
  · intro aligned
    rw [joined, aligned]


/-- With the stated coupling inverses, all signed echoes match exactly when the
effective return `P * S` equals the reference `R`. This determines `S` uniquely
when the preparation `P` is invertible. -/
theorem all_echoes_iff [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (P R S : Matrix B B ℚ)
    (L : Matrix B E ℚ) (D : Matrix E B ℚ)
    (left : L * U.toBlocks₁₂ = 1) (right : U.toBlocks₂₁ * D = 1) :
    (∀ n, echo (prepare U P) S n = echo U R n) ↔ P*S = R := by
  constructor
  · intro same
    exact (second_echo_iff U P R S L D left right).mp (same 2)
  · intro aligned n
    unfold echo
    rw [prepare_assoc, aligned]

/-- In the sign class the second signed echo determines the transported bath wire. -/
theorem second_echo_sign_wire_iff [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (s : B → Bool) (R S : Matrix B B ℚ)
    (L : Matrix B E ℚ) (D : Matrix E B ℚ)
    (left : L * U.toBlocks₁₂ = 1) (right : U.toBlocks₂₁ * D = 1) :
    echo (prepare U (signs s)) S 2 = echo U R 2 ↔ S = signs s * R := by
  rw [second_echo_iff U (signs s) R S L D left right]
  constructor
  · intro aligned
    have transported := congrArg (fun X => signs s * X) aligned
    simpa only [← Matrix.mul_assoc, signs_square, one_mul] using transported
  · rintro rfl
    rw [← Matrix.mul_assoc, signs_square, one_mul]

private theorem pulse_factor [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (R : Matrix B B ℚ) (s : B → Bool) (x : E → ℚ) :
    (echo (prepare U (signs s)) R 2).mulVec x =
      (U.toBlocks₁₁*U.toBlocks₁₁).mulVec x +
      U.toBlocks₁₂.mulVec (fun b => polarity (s b) * (R.mulVec (U.toBlocks₂₁.mulVec x)) b) := by
  have action (z : B → ℚ) : (signs s).mulVec z = fun b => polarity (s b)*z b := by
    funext b
    simp [signs, Matrix.mulVec, dotProduct, diagonal_apply]
  simp only [echo_two, prepare, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    add_mulVec, ← Matrix.mulVec_mulVec, action]

/-- With signed exterior amplitudes and a left inverse of the incoming coupling,
one coherent pulse resolves exactly the signs on the bath coordinates it returns to. -/
theorem one_pulse_iff [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (R : Matrix B B ℚ) (L : Matrix B E ℚ) (left : L*U.toBlocks₁₂=1)
    (s t : B → Bool) (x : E → ℚ) :
    (echo (prepare U (signs s)) R 2).mulVec x = (echo (prepare U (signs t)) R 2).mulVec x ↔
    ∀ b, (R.mulVec (U.toBlocks₂₁.mulVec x)) b ≠ 0 → s b = t b := by
  rw [pulse_factor, pulse_factor, add_right_inj]
  constructor
  · intro same b hb
    have undo := congrArg L.mulVec same
    simp only [Matrix.mulVec_mulVec, left, one_mulVec] at undo
    rw [Matrix.mulVec_mulVec] at hb
    have sg := (mul_left_inj' hb).mp (congrFun undo b)
    exact (by decide +kernel : Function.Injective polarity) sg
  · intro same
    apply congrArg U.toBlocks₁₂.mulVec
    funext b
    by_cases hb : (R.mulVec (U.toBlocks₂₁.mulVec x)) b = 0
    · simp [hb]
    · rw [same b hb]

/-- A right inverse of the outgoing coupling supplies a single reference pulse
that excites every named bath mode. Its second signed exterior reading identifies
all the hidden input orientations simultaneously on the identity wire. -/
theorem reference_pulse_identifies [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (L : Matrix B E ℚ) (D : Matrix E B ℚ)
    (left : L*U.toBlocks₁₂=1) (right : U.toBlocks₂₁*D=1) (s t : B → Bool) :
    let x := D.mulVec (fun _ : B => (1 : ℚ))
    (echo (prepare U (signs s)) 1 2).mulVec x = (echo (prepare U (signs t)) 1 2).mulVec x ↔ s=t := by
  dsimp only
  rw [one_pulse_iff U 1 L left]
  simp only [one_mulVec, Matrix.mulVec_mulVec, right, ne_eq, one_ne_zero, not_false_eq_true,
    true_implies]
  exact funext_iff.symm


section ReferenceReceipt

open TwoBathCovariance (Full Block Mode actualEmission emitted actual_rotated emitted_injective hotGram)

/-- Existing exterior thermal emission is exactly the exterior submatrix of the
full fresh output covariance, at the same named cold and hot variances. -/
theorem actual_entry (U : Full ℚ) (cold hot : ℚ) (i j : Mode) :
    actualEmission U cold hot i j = freshCov U ![cold, hot] (.inl i) (.inl j) := by
  simp [actualEmission, freshCov, mul_apply, Fin.sum_univ_two, diagonal_apply, toBlocks₁₂]
  ring

private theorem sign_of_square_one (x : ℚ) (h : x^2 = 1) : ∃ s : Bool, x = polarity s := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm) with hp | hn
  · exact ⟨false, hp⟩
  · exact ⟨true, hn⟩

private theorem diagonal_of_axes (Q : Block ℚ) (hq : Q.transpose*Q=1)
    (axis : hotGram Q = hotGram (1 : Block ℚ)) : ∃ s : Mode → Bool, Q = signs s := by
  have c01 := congrFun (congrFun axis 0) 0
  have c11 := congrFun (congrFun axis 1) 1
  simp only [hotGram, Matrix.of_apply, one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_mul,
    one_apply_eq, one_mul] at c01 c11
  have z01 : Q 0 1 = 0 := by nlinarith
  have p11 : Q 1 1 ^ 2 = 1 := by nlinarith
  have dot := congrFun (congrFun hq 0) 1
  simp [mul_apply, Fin.sum_univ_two, z01] at dot
  have nz : Q 1 1 ≠ 0 := by intro h; rw [h] at p11; norm_num at p11
  have z10 : Q 1 0 = 0 := dot.resolve_right nz
  have len := congrFun (congrFun hq 0) 0
  simp [mul_apply, Fin.sum_univ_two, z10] at len
  obtain ⟨s₀, e₀⟩ := sign_of_square_one (Q 0 0) (by nlinarith)
  obtain ⟨s₁, e₁⟩ := sign_of_square_one (Q 1 1) p11
  refine ⟨![s₀, s₁], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signs, e₀, e₁, z01, z10]

/-- For two real-rational lossless completions, an invertible reference
bath-to-exterior block and two unequal nonnegative variances upgrade the existing
exterior covariance and complete signed exterior-input frame to `SameFresh`.
The comparison concerns the two specified realizations. -/
theorem exterior_receipt_iff (U V : Full ℚ) (cold hot : ℚ)
    (orthU : U.transpose*U=1) (orthV : V.transpose*V=1)
    (coupling : U.toBlocks₁₂.det ≠ 0) (gap : cold ≠ hot) (hc : 0 ≤ cold) (hh : 0 ≤ hot) :
    ((∀ i j, V i (.inl j) = U i (.inl j)) ∧ actualEmission V cold hot = actualEmission U cold hot) ↔
      SameFresh U V := by
  constructor
  · rintro ⟨frame, cov⟩
    obtain ⟨Q, qOrth, qFrame⟩ := TwoBathCovariance.shared_frame U V orthU orthV frame
    have ref := actual_rotated U (1 : Block ℚ) cold hot (by simp)
    simp only [fromBlocks_one, mul_one] at ref
    have rot := actual_rotated U Q cold hot qOrth
    rw [qFrame] at cov
    have axes := emitted_injective U.toBlocks₁₂ cold hot coupling gap
      (rot.symm.trans (cov.trans ref))
    obtain ⟨s, hs⟩ := diagonal_of_axes Q qOrth axes
    exact (sameFresh_iff U V).mpr ⟨s, by rw [prepare_matrix, ← hs]; exact qFrame⟩
  · rintro ⟨frame, cov⟩
    refine ⟨frame, ?_⟩
    ext i j
    rw [actual_entry, actual_entry]
    have settings (b : Mode) : 0 ≤ (![cold, hot] : Mode → ℚ) b := by
      fin_cases b
      · exact hc
      · exact hh
    exact congrFun (congrFun (cov _ settings) (.inl i)) (.inl j)

end ReferenceReceipt

/-- Apply the same device at both scatterings. At the interposed connector,
`G` routes the exterior outputs and `R` routes the bath outputs. Initial bath
input is zero. The result is the exterior amplitude response. -/
def twoPass [Fintype E] [Fintype B] (U : Device E B)
    (G : Matrix E E ℚ) (R : Matrix B B ℚ) : Matrix E E ℚ :=
  toBlocks₁₁ ((U*fromBlocks G 0 0 R)*U)

theorem twoPass_paths [Fintype E] [Fintype B] (U : Device E B)
    (G : Matrix E E ℚ) (R : Matrix B B ℚ) :
    twoPass U G R = (U.toBlocks₁₁*G)*U.toBlocks₁₁ + (U.toBlocks₁₂*R)*U.toBlocks₂₁ := by
  unfold twoPass
  conv_lhs =>
    rw [← fromBlocks_toBlocks U, fromBlocks_multiply, fromBlocks_multiply]
  simp

/-- An unchanged exterior arm gives the second repeated echo. -/
theorem twoPass_identity_eq_second_echo [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (R : Matrix B B ℚ) : twoPass U 1 R = echo U R 2 := by
  rw [twoPass_paths, echo_two, mul_one]

/-- Total exterior power in response to a unit signed amplitude on port `j`. -/
def pulsePower [Fintype E] (M : Matrix E E ℚ) (j : E) : ℚ := ∑ i, M i j ^ 2

/-- Reciprocity in the same signed input and output port frame fixes all the
calibration signs when each named bath mode couples to an exterior row. -/
theorem reciprocal_rigid [Fintype B] [DecidableEq B] (U V : Device E B)
    (fresh : SameFresh U V) (uSym : U.transpose = U) (vSym : V.transpose = V)
    (coupled : ∀ b : B, ∃ j : E, U (.inl j) (.inr b) ≠ 0) : V = U := by
  obtain ⟨s, align⟩ := (sameFresh_iff U V).mp fresh
  have col (i) (b) : V i (.inr b) = U i (.inr b)*polarity (s b) := by
    rw [align, prepare_signs_inr]
  have fixed (b : B) : polarity (s b) = 1 := by
    obtain ⟨j, hj⟩ := coupled b
    have vert : V (.inl j) (.inr b) = U (.inl j) (.inr b) := calc
      _ = V (.inr b) (.inl j) := congrFun (congrFun vSym (.inr b)) (.inl j)
      _ = U (.inr b) (.inl j) := fresh.1 _ _
      _ = U (.inl j) (.inr b) := (congrFun (congrFun uSym (.inr b)) (.inl j)).symm
    apply (mul_right_inj' hj).mp
    simpa only [mul_one] using (col (.inl j) b).symm.trans vert
  ext i j
  cases j with
  | inl j => exact fresh.1 i j
  | inr b => rw [col, fixed, mul_one]

/-- A fixed two-pass signed test suffices at every depth under the same
visibility of the incoming coupling and reachability of the outgoing coupling. -/
theorem second_echo_complete [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    (U : Device E B) (P R S : Matrix B B ℚ)
    (L : Matrix B E ℚ) (D : Matrix E B ℚ)
    (left : L * U.toBlocks₁₂ = 1) (right : U.toBlocks₂₁ * D = 1) :
    echo (prepare U P) S 2 = echo U R 2 ↔ ∀ n, echo (prepare U P) S n = echo U R n := by
  exact (second_echo_iff U P R S L D left right).trans (all_echoes_iff U P R S L D left right).symm


section Delay

open Fin.NatCast

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A lossless directed routing of named ports. An incoming port contributes
one real sign to the amplitude along its unique outgoing wire. -/
def signedRouting (p : Equiv.Perm I) (flip : I → Bool) : Matrix I I ℚ :=
  fun i j => if i = p j then polarity (flip j) else 0

theorem routing_lossless (p : Equiv.Perm I) (flip : I → Bool) :
    (signedRouting p flip).transpose * signedRouting p flip = 1 := by
  ext i j
  by_cases eq : i=j
  · subst j
    cases h : flip i <;> simp [mul_apply, signedRouting, mul_ite, polarity, h]
  · simp [mul_apply, signedRouting, ite_mul, mul_ite, eq, Ne.symm eq, one_apply]

/-- The signed impulse follows the orbit of the physical routing permutation.
At a return the measured amplitude is the product of the orientations passed
by that orbit. -/
theorem routing_power (p : Equiv.Perm I) (flip : I → Bool) (n : ℕ) (i j : I) :
    (signedRouting p flip ^ n) i j =
      if i = (p : I → I)^[n] j then
        ∏ k ∈ Finset.range n, polarity (flip ((p : I → I)^[k] j)) else 0 := by
  induction n generalizing i with
  | zero => simp [one_apply]
  | succ n ih =>
    rw [pow_succ', mul_apply]
    simp only [ih, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Function.iterate_succ_apply', Finset.prod_range_succ]
    by_cases h : i = p ((p : I → I)^[n] j) <;> simp [signedRouting, h, mul_comm]

private abbrev DelayPort (n : ℕ) := Fin 1 ⊕ Fin (n+1)
private abbrev address (n : ℕ) : DelayPort n ≃ Fin (1+(n+1)) := finSumFinEquiv
private def cycle (n : ℕ) : Equiv.Perm (DelayPort n) :=
  ((address n).trans (finRotate _)).trans (address n).symm

private def lastFlip (n : ℕ) (reversed : Bool) (i : DelayPort n) : Bool :=
  if (address n i).val = n+1 then reversed else false

/-- One exterior port and `n+1` bath memory cells in a lossless directed cycle.
Only the last incoming bath wire may reverse its sign. -/
def delayDevice (n : ℕ) (reversed : Bool) : Device (Fin 1) (Fin (n+1)) :=
  signedRouting (cycle n) (lastFlip n reversed)

private theorem address_origin (n : ℕ) :
    address n (.inl 0) = (0 : Fin (1+(n+1))) := by
  apply Fin.ext
  simp [address, finSumFinEquiv_apply_left]

private theorem address_orbit (n k : ℕ) :
    address n ((cycle n : DelayPort n → DelayPort n)^[k] (.inl 0)) = (k : Fin (1+(n+1))) := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply, Nat.cast_zero] using address_origin n
  | succ k ih =>
    have step (i : DelayPort n) : address n (cycle n i) = finRotate _ (address n i) := by simp [cycle]
    rw [Function.iterate_succ_apply', step, finRotate_apply, ih]
    apply Fin.ext
    exact (Nat.add_mod _ _ _).symm

private theorem address_before {n k : ℕ} (before : k < n+2) :
    (address n ((cycle n : DelayPort n → DelayPort n)^[k] (.inl 0))).val = k := by
  rw [address_orbit, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem delay_sameFresh (n : ℕ) :
    SameFresh (delayDevice n false) (delayDevice n true) := by
  let s (b : Fin (n+1)) := lastFlip n true (.inr b)
  apply (sameFresh_iff ..).mpr
  refine ⟨s, ?_⟩
  ext i j
  cases j with
  | inl j =>
    obtain rfl : j=0 := Subsingleton.elim _ _
    rw [prepare_inl]
    simp [delayDevice, signedRouting, lastFlip]
  | inr b =>
    rw [prepare_signs_inr]
    by_cases path : i=cycle n (.inr b)
    · simp [delayDevice, signedRouting, lastFlip, path, s, polarity]
    · simp [delayDevice, signedRouting, path]

/-- Before the first completion of the cycle, the exterior gets no returning
amplitude after the initial impulse at count zero. -/
theorem delay_before (n : ℕ) (reversed : Bool) (k : ℕ) (before : k < n+2) :
    echo (delayDevice n reversed) 1 k = (if k=0 then 1 else 0) := by
  by_cases hz : k=0
  · subst k
    ext i j
    simp [echo, toBlocks₁₁, one_apply]
  · have miss : (Sum.inl 0 : DelayPort n) ≠ (cycle n : DelayPort n → DelayPort n)^[k] (.inl 0) := by
      intro hit
      have vals := congrArg (fun j : DelayPort n => (address n j).val) hit
      simp only [address_origin, Fin.val_zero, address_before before] at vals
      omega
    ext i j
    obtain rfl : i=0 := Subsingleton.elim _ _
    obtain rfl : j=0 := Subsingleton.elim _ _
    simp only [echo, prepare_one, delayDevice, toBlocks₁₁, Matrix.of_apply, routing_power, if_neg miss, if_neg hz,
      Matrix.zero_apply]

/-- The echo at the first return records the unknown final-wire orientation. -/
theorem delay_first (n : ℕ) (reversed : Bool) :
    echo (delayDevice n reversed) 1 (n+2) 0 0 = polarity reversed := by
  let p : Equiv.Perm (DelayPort n) := cycle n
  let j : DelayPort n := .inl 0
  have back : j = (p : DelayPort n → DelayPort n)^[n+2] j := by
    apply (address n).injective
    dsimp only [j, p]
    rw [address_origin, address_orbit]
    apply Fin.ext
    simp only [Fin.val_zero, Fin.val_natCast, show 1+(n+1)=n+2 by omega, Nat.mod_self]
  rw [echo, prepare_one]
  change (signedRouting p (lastFlip n reversed) ^ (n+2)) j j = _
  rw [routing_power, if_pos back]
  calc
    _ = polarity (lastFlip n reversed ((p : DelayPort n → DelayPort n)^[n+1] j)) := by
      apply Finset.prod_eq_single (n+1)
      · intro k hk ne
        dsimp only [p, j]
        rw [lastFlip, address_before (Finset.mem_range.mp hk), if_neg ne]
        rfl
      · simp
    _ = _ := by
      dsimp only [p, j]
      rw [lastFlip, address_before (by omega), if_pos rfl]

/-- The length of a sufficient identity-wire signed echo prefix has no uniform
bound as the bath dimension grows. The two lossless devices agree on the entire
fresh calibration and on the prefix, then return opposite unit amplitudes. -/
theorem delayed_separation (n : ℕ) :
    let U := delayDevice n false
    let V := delayDevice n true
    U.transpose*U=1 ∧ V.transpose*V=1 ∧ SameFresh U V ∧
    (∀ k < n+2, echo U 1 k = echo V 1 k) ∧
    echo U 1 (n+2) 0 0 = 1 ∧ echo V 1 (n+2) 0 0 = -1 := by
  exact ⟨routing_lossless .., routing_lossless .., delay_sameFresh n,
    fun k hk => (delay_before n false k hk).trans (delay_before n true k hk).symm,
    delay_first n false, delay_first n true⟩

end Delay

end Max.BathReturnCalibration
