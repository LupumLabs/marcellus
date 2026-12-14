import Max.Fracture.FrozenPatchNoisyEndpoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Irrational

/-! # A quadratic contact forced by a positive-noise raw record

The three rational reads force lifetime one. The exposing polynomial uses
the positive square root of six. The contact equations explain why the
rational affine evidence lane cannot certify the same upper endpoint.
-/

namespace Max.FrozenPatchNoisyQuadraticContact

open FrozenPatchNoisyProbeCertificates FrozenPatchNoisyEndpoint
open scoped BigOperators Topology

set_option autoImplicit false

noncomputable section

def record : Record :=
  ⟨1, 1/2, #[⟨0, -1, 1747/3000, 1/1000⟩,
    ⟨1, -1/2, 4589/36000, 1/1000⟩, ⟨2, -7/12, 887309/5184000, 1/1000⟩]⟩

private abbrev slot (j : Fin 3) : Fin record.reads.size := j

private theorem floor_value : (record.floor : ℝ) = 1/2 := by norm_num [record]

private def theta : ℝ := Real.sqrt 6

def contact : ℝ := 1 - theta/6

private def otherRoot : ℝ := 1 + theta/6

private theorem theta_sq : theta^2 = 6 := Real.sq_sqrt (by norm_num)

private theorem theta_bounds : 12/5 < theta ∧ theta < 5/2 := by
  have nonnegative : 0 ≤ theta := Real.sqrt_nonneg _
  exact ⟨by nlinarith [theta_sq], by nlinarith [theta_sq]⟩

theorem contact_bounds : 7/12 < contact ∧ contact < 3/5 := by
  obtain ⟨lo, hi⟩ := theta_bounds
  unfold contact
  exact ⟨by linarith, by linarith⟩

theorem contact_irrational : Irrational contact := by
  have h : Irrational theta := by norm_num [theta]
  simpa [contact] using (h.div_natCast (m := 6) (by decide)).ratCast_sub 1

private def retention (x : ℝ) : ℝ := 1 - x^2/2
private def first (x : ℝ) : ℝ := (x-1)^2
private def second (x : ℝ) : ℝ := retention x * (x-1/2)^2
private def third (x : ℝ) : ℝ := (retention x * (x-7/12))^2

private theorem kernel_first (x : ℝ) : kernel (record.readAt (slot 0)) x = first x := by
  change (1-x^2/2)^0 * (((-1 : ℚ) : ℝ)+x)^2 = first x
  push_cast
  unfold first
  ring

private theorem kernel_second (x : ℝ) : kernel (record.readAt (slot 1)) x = second x := by
  change (1-x^2/2)^1 * (((-1/2 : ℚ) : ℝ)+x)^2 = second x
  push_cast
  unfold second retention
  ring

private theorem kernel_third (x : ℝ) : kernel (record.readAt (slot 2)) x = third x := by
  change (1-x^2/2)^2 * (((-7/12 : ℚ) : ℝ)+x)^2 = third x
  push_cast
  unfold third retention
  ring

private theorem contact_retention : retention contact = 5/12 + theta/6 := by
  unfold retention contact
  linear_combination -theta_sq / 72

private theorem first_at_contact : first contact = 1/6 := by
  unfold first contact
  linear_combination theta_sq / 36

private theorem second_at_contact : second contact = 1/144 := by
  unfold second
  rw [contact_retention]
  unfold contact
  linear_combination (theta/216 - 7/432) * theta_sq

private theorem third_factor_at_contact : retention contact * (contact-7/12) = 1/144 := by
  rw [contact_retention]
  unfold contact
  linear_combination -theta_sq / 36

private theorem third_at_contact : third contact = 1/20736 := by
  norm_num [third, third_factor_at_contact]

private def measured (constant c₀ c₁ c₂ x : ℝ) : ℝ :=
  constant + c₀ * first x + c₁ * second x + c₂ * third x

private def exposureConstant : ℝ := -2335/52992 + 871*theta/158976
private def coefficient₀ : ℝ := 12757/52992 - 6097*theta/158976
private def coefficient₁ : ℝ := 3805/6624 + 871*theta/6624

private theorem coefficient₀_pos : 0 < coefficient₀ := by
  unfold coefficient₀
  linarith [theta_bounds.2]

private theorem coefficient₁_pos : 0 < coefficient₁ := by
  unfold coefficient₁
  linarith [theta_bounds.1]

private def exposureValue (x : ℝ) : ℝ :=
  measured exposureConstant coefficient₀ coefficient₁ (-1) x

private def remainingFactor (x : ℝ) : ℝ :=
  x^2 + (11-theta)*x/6 + 89/276 - 77*theta/368

private theorem exposure_factor (x : ℝ) :
    exposureValue x = x * (otherRoot-x) * (x-contact)^2 * remainingFactor x / 4 := by
  unfold exposureValue measured exposureConstant coefficient₀ coefficient₁
    first second third retention remainingFactor contact otherRoot
  linear_combination
    (-x*(13248*x^3 + 588*x^2 - 184*x*theta^2 + 1742*x*theta - 21120*x -
      231*theta^2 + 1742*theta + 4794)/953856) * theta_sq

private theorem remaining_negative {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ -1/2) :
    remainingFactor x < 0 := by
  have atLeft : remainingFactor (-1) < 0 := by
    unfold remainingFactor
    linarith [theta_bounds.1, theta_bounds.2]
  have atRight : remainingFactor (-1/2) < 0 := by
    unfold remainingFactor
    linarith [theta_bounds.1, theta_bounds.2]
  have leftWeight : 0 ≤ -2*x-1 := by linarith
  have rightWeight : 0 ≤ 2*x+2 := by linarith
  have chord : remainingFactor x =
      (-2*x-1) * remainingFactor (-1) + (2*x+2) * remainingFactor (-1/2) +
      (x+1)*(x+1/2) := by unfold remainingFactor; ring
  rw [chord]
  have cap := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x+1 by linarith) (show x+1/2 ≤ 0 by linarith)
  by_cases interior : -1 < x
  · have strict := mul_neg_of_pos_of_neg (show 0 < 2*x+2 by linarith) atRight
    linarith [mul_nonpos_of_nonneg_of_nonpos leftWeight atLeft.le]
  · have endpoint : x = -1 := le_antisymm (le_of_not_gt interior) lo
    norm_num [endpoint]
    exact atLeft

private theorem remaining_positive {x : ℝ} (lo : 1/2 ≤ x) : 0 < remainingFactor x := by
  have atFloor : 0 < remainingFactor (1/2) := by
    unfold remainingFactor
    linarith [theta_bounds.2]
  have difference : remainingFactor x - remainingFactor (1/2) =
      (x-1/2)*(x+1/2+(11-theta)/6) := by unfold remainingFactor; ring
  have nonnegative := mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ x+1/2+(11-theta)/6 by linarith [theta_bounds.2])
  linarith

private theorem remaining_root {x : ℝ} (physical : Allowed (1/2 : ℝ) x) :
    0 ≤ exposureValue x ∧ (exposureValue x = 0 ↔ x = 0 ∨ x = contact) := by
  have other_gt : 1 < otherRoot := by unfold otherRoot; linarith [theta_bounds.1]
  have positive_contact : 0 < contact := by linarith [contact_bounds.1]
  rcases physical with rfl | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · simp [exposure_factor]
  · have negative : x < 0 := by linarith
    have apart : x ≠ contact := ne_of_lt (negative.trans positive_contact)
    have factor : 0 < exposureValue x := by
      rw [exposure_factor]
      apply div_pos _ (by norm_num)
      have firstFactors : x * (otherRoot-x) * (x-contact)^2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos negative (by linarith))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr apart))
      exact mul_pos_of_neg_of_neg firstFactors (remaining_negative lo (by linarith))
    exact ⟨factor.le, by simp [factor.ne', negative.ne, apart]⟩
  · have positive : 0 < x := by linarith
    have factor : 0 < x * (otherRoot-x) := mul_pos positive (by linarith)
    rw [exposure_factor]
    have atRoot : x*(otherRoot-x)*(x-contact)^2*remainingFactor x/4 = 0 ↔ x = contact := by
      simp [factor.ne', (remaining_positive lo).ne', sub_eq_zero]
    exact ⟨div_nonneg (mul_nonneg (mul_nonneg factor.le (sq_nonneg _))
      (remaining_positive lo).le) (by norm_num), by rw [atRoot, or_iff_right positive.ne']⟩

private def row (a c₀ c₁ c₂ : ℝ) : AffineRow record :=
  ⟨a, ![c₀,c₁,c₂]⟩

private theorem eval_row (a c₀ c₁ c₂ x : ℝ) :
    (row a c₀ c₁ c₂).eval x = measured a c₀ c₁ c₂ x := by
  change a + (∑ j : Fin 3, ![c₀,c₁,c₂] j * kernel (record.readAt (slot j)) x) = _
  rw [Fin.sum_univ_three, kernel_first, kernel_second, kernel_third]
  change a + (c₀*first x + c₁*second x + c₂*third x) = _
  unfold measured
  ring

private theorem eval_row_fun (a c₀ c₁ c₂ : ℝ) : (row a c₀ c₁ c₂).eval = measured a c₀ c₁ c₂ :=
  funext (eval_row a c₀ c₁ c₂)

private theorem center_row (a c₀ c₁ c₂ : ℝ) :
    (row a c₀ c₁ c₂).center = a + c₀*(1747/3000) + c₁*(4589/36000) + c₂*(887309/5184000) := by
  change a * (record.mass : ℝ) + (∑ j : Fin 3, ![c₀,c₁,c₂] j * (record.readAt (slot j)).observed) = _
  rw [Fin.sum_univ_three]
  change a * ((1 : ℚ) : ℝ) +
    (c₀*((1747/3000 : ℚ) : ℝ) + c₁*((4589/36000 : ℚ) : ℝ) + c₂*((887309/5184000 : ℚ) : ℝ)) = _
  push_cast
  ring

private theorem debit_row (a c₀ c₁ c₂ : ℝ) :
    (row a c₀ c₁ c₂).debit = (|c₀|+|c₁|+|c₂|)/1000 := by
  change (∑ j : Fin 3, ((record.readAt (slot j)).radius : ℝ) * |![c₀,c₁,c₂] j|) = _
  rw [Fin.sum_univ_three]
  change (((1/1000 : ℚ) : ℝ) * |c₀| + ((1/1000 : ℚ) : ℝ) * |c₁| + ((1/1000 : ℚ) : ℝ) * |c₂|) = _
  push_cast
  ring

def exposingRow : AffineRow record := row exposureConstant coefficient₀ coefficient₁ (-1)

theorem exposure : ZeroExposure exposingRow := by
  constructor
  · intro x physical
    rw [floor_value] at physical
    rw [exposingRow, eval_row]
    exact (remaining_root physical).1
  · rw [exposingRow, AffineRow.upperValue, center_row, debit_row, abs_of_pos coefficient₀_pos,
      abs_of_pos coefficient₁_pos]
    norm_num [exposureConstant, coefficient₀, coefficient₁]
    ring

private def witnessDrives : Fin 2 → ℝ := ![0,contact]
private def witnessWeights : Fin 2 → ℝ := fun _ => 1/2

theorem record_valid : record.Valid := by decide +kernel

private theorem witness_read (j : Fin 3) :
    prediction (record.readAt (slot j)) witnessDrives witnessWeights = (![7/12,37/288,7057/41472] : Fin 3 → ℝ) j := by
  unfold prediction
  rw [Fin.sum_univ_two]
  change (1/2)*kernel (record.readAt (slot j)) 0 + (1/2)*kernel (record.readAt (slot j)) contact = _
  fin_cases j
  · change (1/2)*kernel (record.readAt (slot 0)) 0 + (1/2)*kernel (record.readAt (slot 0)) contact = 7/12
    rw [kernel_first, kernel_first, first_at_contact]
    norm_num [first]
  · change (1/2)*kernel (record.readAt (slot 1)) 0 + (1/2)*kernel (record.readAt (slot 1)) contact = 37/288
    rw [kernel_second, kernel_second, second_at_contact]
    norm_num [second, retention]
  · change (1/2)*kernel (record.readAt (slot 2)) 0 + (1/2)*kernel (record.readAt (slot 2)) contact = 7057/41472
    rw [kernel_third, kernel_third, third_at_contact]
    norm_num [third, retention]

private theorem witness_fits : Fits record witnessDrives witnessWeights := by
  refine ⟨fun _ => by norm_num [witnessWeights], ?_, ?_, ?_⟩
  · intro i
    rw [floor_value]
    have lo : 1/2 ≤ contact := by linarith [contact_bounds.1]
    have hi : contact ≤ 1 := by linarith [contact_bounds.2]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨lo,hi⟩)
  · norm_num [Fin.sum_univ_two, witnessWeights, record]
  · change ∀ j : Fin 3, |prediction (record.readAt (slot j)) witnessDrives witnessWeights -
      (record.readAt (slot j)).observed| ≤ ((record.readAt (slot j)).radius : ℝ)
    intro j
    rw [witness_read]
    fin_cases j <;> norm_num [Record.readAt, record]

private theorem witness_lifetime : lifetime witnessDrives witnessWeights = 1 := by
  have nz : contact ≠ 0 := ne_of_gt (by linarith [contact_bounds.1])
  norm_num [lifetime, witnessDrives, witnessWeights, Fin.sum_univ_two, pointLifetime, nz]

theorem equality_state : FeasibleAt record 1 :=
  ⟨2, witnessDrives, witnessWeights, witness_fits, witness_lifetime⟩

private def retained : Set ℝ := {0,contact}

private theorem complete_contacts (x : ℝ) (allowed : Allowed (record.floor : ℝ) x)
    (vanishes : exposingRow.eval x = 0) : x ∈ retained := by
  rw [floor_value] at allowed
  rw [exposingRow, eval_row] at vanishes
  have root := (remaining_root allowed).2.mp vanishes
  simpa [retained] using root

private def upperRow : AffineRow record := row (14112/7055) 0 0 (-41472/7055)
private def lowerRow : AffineRow record := row (12/5) (-12/5) 0 0

private theorem bounds_on_contacts (x : ℝ) (member : x ∈ retained) :
    upperRow.eval x = pointLifetime x ∧ lowerRow.eval x = pointLifetime x := by
  have nz : contact ≠ 0 := ne_of_gt (by linarith [contact_bounds.1])
  rcases (show x = 0 ∨ x = contact by simpa [retained] using member) with rfl | rfl
  · norm_num [upperRow, lowerRow, eval_row, measured, first, third, retention, pointLifetime]
  · norm_num [upperRow, lowerRow, eval_row, measured, first_at_contact, third_at_contact, pointLifetime, nz]

/-- The restricted rows charge the original box again and meet at lifetime one. -/
theorem lifetime_eq_one {ι : Type*} [Fintype ι] {drive conductance : ι → ℝ}
    (fits : Fits record drive conductance) : lifetime drive conductance = 1 := by
  have upper := exposure.upper_sound fits complete_contacts
    (fun x hx => (bounds_on_contacts x hx).1.ge)
  have lower := exposure.lower_sound fits complete_contacts
    (fun x hx => (bounds_on_contacts x hx).2.le)
  norm_num [upperRow, AffineRow.upperValue, center_row, debit_row] at upper
  norm_num [lowerRow, AffineRow.lowerValue, center_row, debit_row] at lower
  exact le_antisymm upper lower

theorem feasible_iff (heat : ℝ) : FeasibleAt record heat ↔ heat = 1 := by
  constructor
  · rintro ⟨_, _, _, fits, rfl⟩
    exact lifetime_eq_one fits
  · rintro rfl
    exact equality_state

theorem every_fit_uses_contact {ι : Type*} [Fintype ι] {drive conductance : ι → ℝ}
    (fits : Fits record drive conductance) : ∃ i, 0 < conductance i ∧ drive i = contact := by
  by_contra! absent
  have lifetime_zero : lifetime drive conductance = 0 := by
    unfold lifetime
    apply Finset.sum_eq_zero
    intro i _
    by_cases positive : 0 < conductance i
    · have member := exposure.retains fits complete_contacts i positive
      have atZero : drive i = 0 :=
        (show drive i = 0 ∨ drive i = contact by simpa [retained] using member).resolve_right
          (absent i positive)
      simp [pointLifetime, atZero]
    · rw [le_antisymm (le_of_not_gt positive) (fits.nonnegative i), zero_mul]
  linarith only [lifetime_zero, lifetime_eq_one fits]

theorem no_rational_drives {ι : Type*} [Fintype ι] (drive : ι → ℚ) (conductance : ι → ℝ) :
    ¬ Fits record (fun i => (drive i : ℝ)) conductance := by
  intro fits
  obtain ⟨i, _, equal⟩ := every_fit_uses_contact fits
  exact contact_irrational ⟨drive i, equal⟩

private theorem retention_derivative (x : ℝ) : HasDerivAt retention (-x) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (((hasDerivAt_id x).fun_pow 2).div_const 2)
  exact h.congr_deriv (by simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring)

private theorem first_derivative : HasDerivAt first (-theta/3) contact := by
  have h := ((hasDerivAt_id contact).sub_const (1 : ℝ)).fun_pow 2
  exact h.congr_deriv (by simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, contact]; ring)

private theorem second_derivative : HasDerivAt second (19*theta/72-1/2) contact := by
  have h := (retention_derivative contact).fun_mul
    (((hasDerivAt_id contact).sub_const (1/2 : ℝ)).fun_pow 2)
  apply h.congr_deriv
  simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, contact_retention]
  unfold contact
  linear_combination (theta/216 - 1/9) * theta_sq

private theorem third_derivative : HasDerivAt third (29*theta/5184-1/432) contact := by
  have h := ((retention_derivative contact).fun_mul
    ((hasDerivAt_id contact).sub_const (7/12 : ℝ))).fun_pow 2
  apply h.congr_deriv
  simp only [id, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  rw [third_factor_at_contact, contact_retention]
  unfold contact
  linear_combination -theta_sq/2592

private theorem measured_derivative (a c₀ c₁ c₂ : ℝ) :
    HasDerivAt (measured a c₀ c₁ c₂)
      ((-c₁/2-c₂/432)+(-c₀/3+19*c₁/72+29*c₂/5184)*theta) contact := by
  have h := (((hasDerivAt_const contact a).fun_add (first_derivative.const_mul c₀)).fun_add
    (second_derivative.const_mul c₁)).fun_add (third_derivative.const_mul c₂)
  exact h.congr_deriv (by ring)

private theorem split_irrational {u v : ℚ} (zero : (u : ℝ) + (v : ℝ)*theta = 0) :
    u = 0 ∧ v = 0 := by
  have vz : v = 0 := by
    by_contra nz
    have realNZ : (v : ℝ) ≠ 0 := by exact_mod_cast nz
    have value : theta = ((-u/v : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_neg, eq_div_iff realNZ]
      linear_combination zero
    have irrational : Irrational theta := by norm_num [theta]
    exact irrational ⟨_, value.symm⟩
  subst v
  exact ⟨by exact_mod_cast (show (u : ℝ) = 0 by simpa using zero), rfl⟩

private theorem contact_minimum {f : ℝ → ℝ} {value : ℝ} (point : f contact = value)
    (lower : ∀ x ∈ Set.Icc (1/2 : ℝ) 1, value ≤ f x) : IsLocalMin f contact := by
  have neighborhood : Set.Icc (1/2 : ℝ) 1 ∈ 𝓝 contact :=
    Icc_mem_nhds (by linarith [contact_bounds.1]) (by linarith [contact_bounds.2])
  change ∀ᶠ x in 𝓝 contact, f contact ≤ f x
  filter_upwards [neighborhood] with x hx
  rw [point]
  exact lower x hx

private theorem rational_row_eq (m : Multipliers record) :
    AffineRow.ofMultipliers m =
      row m.constant (m.coefficient (slot 0)) (m.coefficient (slot 1)) (m.coefficient (slot 2)) := by
  unfold AffineRow.ofMultipliers row
  congr 1
  funext j
  change Fin 3 at j
  fin_cases j <;> rfl

private theorem rational_contacts {a c₀ c₁ c₂ z h : ℚ}
    (atZero : measured a c₀ c₁ c₂ 0 = (z : ℝ))
    (atContact : measured a c₀ c₁ c₂ contact = (h : ℝ))
    (minimum : IsLocalMin (measured a c₀ c₁ c₂) contact) :
    a + c₀ + c₁/4 + 49*c₂/144 = z ∧
    a + c₀/6 + c₁/144 + c₂/20736 = h ∧
    -c₁/2-c₂/432 = 0 ∧ -c₀/3+19*c₁/72+29*c₂/5184 = 0 := by
  have realAtZero : ((a + c₀ + c₁/4 + 49*c₂/144 : ℚ) : ℝ) = (z : ℝ) := by
    push_cast
    norm_num [measured, first, second, third, retention] at atZero
    linear_combination atZero
  have realAtContact : ((a + c₀/6 + c₁/144 + c₂/20736 : ℚ) : ℝ) = (h : ℝ) := by
    push_cast
    rw [measured, first_at_contact, second_at_contact, third_at_contact] at atContact
    linear_combination atContact
  have flat := minimum.hasDerivAt_eq_zero (measured_derivative a c₀ c₁ c₂)
  have split : ((-c₁/2-c₂/432 : ℚ) : ℝ) +
      ((-c₀/3+19*c₁/72+29*c₂/5184 : ℚ) : ℝ)*theta = 0 := by
    push_cast
    linear_combination flat
  exact ⟨by exact_mod_cast realAtZero, by exact_mod_cast realAtContact, split_irrational split⟩

/-- All rational coefficients of an original-record zero exposure vanish
for this positive-noise record. -/
theorem rational_exposure_trivial {m : Multipliers record} (zero : ZeroExposure (.ofMultipliers m)) :
    m.constant = 0 ∧ ∀ j, m.coefficient j = 0 := by
  have atZero := zero.contact witness_fits (0 : Fin 2) (by norm_num [witnessWeights])
  have atContact := zero.contact witness_fits (1 : Fin 2) (by norm_num [witnessWeights])
  change (AffineRow.ofMultipliers m).eval 0 = 0 at atZero
  change (AffineRow.ofMultipliers m).eval contact = 0 at atContact
  have minimum : IsLocalMin (AffineRow.ofMultipliers m).eval contact := by
    apply contact_minimum atContact
    intro x hx
    exact zero.nonnegative x (by rw [floor_value]; exact Or.inr (Or.inr hx))
  rw [rational_row_eq, eval_row_fun] at atZero atContact minimum
  obtain ⟨a, b, c, d⟩ := rational_contacts (z := 0) (h := 0)
    (by push_cast; exact atZero) (by push_cast; exact atContact) minimum
  refine ⟨by linarith only [a,b,c,d], ?_⟩
  change ∀ j : Fin 3, m.coefficient (slot j) = 0
  intro j
  fin_cases j
  · change m.coefficient (slot 0) = 0
    linarith only [a,b,c,d]
  · change m.coefficient (slot 1) = 0
    linarith only [a,b,c,d]
  · change m.coefficient (slot 2) = 0
    linarith only [a,b,c,d]

/-- Keeping separate multipliers for both original facets still gives only
the trivial rational first exposure on this record. -/
theorem rational_first_stage_trivial {m : Multipliers record}
    {upper lower : Fin record.reads.size → ℚ}
    (upper_nonnegative : ∀ j, 0 ≤ upper j) (lower_nonpositive : ∀ j, lower j ≤ 0)
    (combines : ∀ j, m.coefficient j = upper j + lower j)
    (nonnegative : ∀ x : ℝ, Allowed (record.floor : ℝ) x → 0 ≤ (AffineRow.ofMultipliers m).eval x)
    (vanishes : m.constant * record.mass + ∑ j,
      (upper j * ((record.readAt j).observed+(record.readAt j).radius) +
       lower j * ((record.readAt j).observed-(record.readAt j).radius)) = 0) :
    m.constant = 0 ∧ ∀ j, upper j = 0 ∧ lower j = 0 := by
  have radius_positive (j : Fin record.reads.size) : 0 < (record.readAt j).radius := by
    change Fin 3 at j
    fin_cases j <;> norm_num [Record.readAt, record]
  have boxed : center record m + debit record m ≤ 0 := by
    rw [← vanishes, center, debit, add_assoc, ← Finset.sum_add_distrib]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro j _
    rw [combines]
    have sizes : |upper j + lower j| ≤ upper j - lower j :=
      abs_le.mpr ⟨by linarith [upper_nonnegative j], by linarith [lower_nonpositive j]⟩
    have scaled := mul_le_mul_of_nonneg_left sizes (radius_positive j).le
    linarith only [scaled]
  have bounded : (AffineRow.ofMultipliers m).upperValue ≤ 0 := by
    rw [AffineRow.ofMultipliers_upperValue]
    exact_mod_cast boxed
  have integral_nonnegative : 0 ≤ (AffineRow.ofMultipliers m).integral witnessDrives witnessWeights :=
    Finset.sum_nonneg fun i _ => mul_nonneg (witness_fits.nonnegative i)
      (nonnegative _ (witness_fits.support i))
  have zero := le_antisymm bounded
    (integral_nonnegative.trans ((AffineRow.ofMultipliers m).integral_bounds witness_fits).2)
  obtain ⟨constant_zero, coefficients_zero⟩ := rational_exposure_trivial ⟨nonnegative, zero⟩
  have opposites (j : Fin record.reads.size) : lower j = -upper j := by
    linarith only [combines j, coefficients_zero j]
  have total : ∑ j, 2*(record.readAt j).radius*upper j = 0 := calc
    _ = m.constant * record.mass + ∑ j,
        (upper j * ((record.readAt j).observed+(record.readAt j).radius) +
         lower j * ((record.readAt j).observed-(record.readAt j).radius)) := by
      rw [constant_zero, zero_mul, zero_add]
      apply Finset.sum_congr rfl
      intro j _
      rw [opposites]
      ring
    _ = 0 := vanishes
  refine ⟨constant_zero, fun j => ?_⟩
  have factors (i : Fin record.reads.size) : 0 < 2*(record.readAt i).radius :=
    mul_pos (by norm_num) (radius_positive i)
  have term_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (factors i).le (upper_nonnegative i))).mp total j (Finset.mem_univ _)
  have upper_zero := (mul_eq_zero.mp term_zero).resolve_left (factors j).ne'
  exact ⟨upper_zero, by rw [opposites, upper_zero, neg_zero]⟩

/-- A rational majorant on the original support has a strict excess over
the attained lifetime even with all three raw error allowances positive. -/
theorem rational_majorant_strict_excess {m : Multipliers record}
    (majorizes : ∀ x : ℝ, Allowed (record.floor : ℝ) x →
      pointLifetime x ≤ (AffineRow.ofMultipliers m).eval x) :
    1 < (AffineRow.ofMultipliers m).upperValue := by
  by_contra! tight
  let q := AffineRow.ofMultipliers m
  have atZero : 0 ≤ q.eval 0 := by simpa [q, pointLifetime] using majorizes 0 (Or.inl rfl)
  have atContact : 2 ≤ q.eval contact := by
    have positive : 0 < contact := by linarith [contact_bounds.1]
    have support : Allowed (record.floor : ℝ) contact := by
      rw [floor_value]
      exact Or.inr (Or.inr ⟨by linarith [contact_bounds.1], by linarith [contact_bounds.2]⟩)
    simpa only [pointLifetime, if_neg positive.ne'] using majorizes contact support
  have average := (q.integral_bounds witness_fits).2.trans tight
  rw [AffineRow.integral, Fin.sum_univ_two] at average
  change (1/2)*q.eval 0 + (1/2)*q.eval contact ≤ 1 at average
  have z : q.eval 0 = 0 := by linarith only [atZero, atContact, average]
  have h : q.eval contact = 2 := by linarith only [atZero, atContact, average]
  have minimum : IsLocalMin q.eval contact := by
    apply contact_minimum h
    intro x hx
    have positive : 0 < x := by linarith [hx.1]
    simpa only [pointLifetime, if_neg positive.ne'] using majorizes x
      (by rw [floor_value]; exact Or.inr (Or.inr hx))
  simp_rw [q, rational_row_eq, eval_row_fun] at z h minimum
  obtain ⟨a, b, c, d⟩ := rational_contacts (z := 0) (h := 2)
    (by push_cast; exact z) (by push_cast; exact h) minimum
  have a_eq : m.constant = 43824/21775 := by linarith only [a,b,c,d]
  have c₀_eq : m.coefficient (slot 0) = -1632/21775 := by linarith only [a,b,c,d]
  have c₁_eq : m.coefficient (slot 1) = 576/21775 := by linarith only [a,b,c,d]
  have c₂_eq : m.coefficient (slot 2) = -124416/21775 := by linarith only [a,b,c,d]
  have atOne := majorizes 1 (by rw [floor_value]; right; right; norm_num)
  rw [rational_row_eq, eval_row, a_eq, c₀_eq, c₁_eq, c₂_eq] at atOne
  norm_num [pointLifetime, measured, first, second, third, retention] at atOne

end

end Max.FrozenPatchNoisyQuadraticContact
