import Max.Arithmetic.DyadicPencilProfile
import Mathlib.Algebra.Polynomial.Div

/-!. Polynomial tests for the three branches of the integral column lattice.
The variable is translation minus one. No factorial is inverted in the lattice. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Module Submodule Polynomial Finset

set_option autoImplicit false

noncomputable section

variable (n : ℕ)

def node (j : Fin 3) : ℤ := 9 ^ j.val - 1

/-- Apply a polynomial in translation minus one to the initial value column. -/
def jet (P : ℤ[X]) : Space n :=
  aeval (translate n - 1) P (column n 0 0 0)

theorem jet_add (P R : ℤ[X]) : jet n (P + R) = jet n P + jet n R := by
  simp [jet]

theorem jet_sub (P R : ℤ[X]) : jet n (P - R) = jet n P - jet n R := by
  simp [jet]

theorem jet_scale (a : ℤ) (P : ℤ[X]) : jet n (C a * P) = a • jet n P := by
  simp [jet]

theorem jet_step (a : ℤ) (P : ℤ[X]) :
    jet n ((X - C a) * P) = translate n (jet n P) - (a + 1) • jet n P := by
  simp [jet, add_smul]
  abel

private theorem jet_zero_row (hn : 0 < n) (P : ℤ[X]) (j : Fin 3) :
    jet n P (⟨0, hn⟩, j) = P.eval (node j) := by
  induction P using Polynomial.induction_on with
  | C a => simp [jet, column, weight]
  | add P R hp hr => simp [jet_add, hp, hr]
  | monomial k a ih =>
    rw [pow_succ', mul_left_comm, ← show X - C (0 : ℤ) = X by simp, jet_step]
    simp [translate, hn, node] at ih ⊢
    rw [ih]
    ring

theorem jet_lower (j : Fin 3) (P : ℤ[X]) (k : ℕ) (i : Fin n) (hi : i.val < k) :
    jet n ((X - C (node j)) ^ k * P) (i, j) = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', mul_assoc, jet_step, show node j + 1 = 9 ^ j.val by simp [node]]
    simp only [translate, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sum_range_succ, dif_pos i.isLt, Nat.choose_self, Nat.cast_one, mul_one]
    rw [sum_eq_zero (fun r hr => by
      have ht := mem_range.mp hr
      rw [dif_pos (show r < n by omega)]
      change jet n ((X - C (node j)) ^ k * P) (⟨r, _⟩, j) * _ = 0
      rw [ih _ (by simp; omega), zero_mul]), zero_add, sub_self]

theorem jet_diagonal (j : Fin 3) (P : ℤ[X]) (k : ℕ) (hk : k < n) :
    jet n ((X - C (node j)) ^ k * P) (⟨k, hk⟩, j) =
      (9 ^ j.val) ^ k * (k.factorial : ℤ) * P.eval (node j) := by
  induction k with
  | zero => simp [jet_zero_row n hk]
  | succ k ih =>
    rw [pow_succ', mul_assoc, jet_step, show node j + 1 = 9 ^ j.val by simp [node]]
    simp only [translate, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sum_range_succ, dif_pos hk, Nat.choose_self, Nat.cast_one, mul_one,
      dif_pos (show k < n by omega), Nat.choose_succ_self_right]
    rw [sum_eq_zero (fun r hr => by
      have ht := mem_range.mp hr
      rw [dif_pos (show r < n by omega), jet_lower n j P k _ ht, zero_mul]),
      ih (by omega), Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

theorem jet_iff (j : Fin 3) (P : ℤ[X]) :
    (∀ i, jet n P (i, j) = 0) ↔ (X - C (node j)) ^ n ∣ P := by
  constructor
  · intro h
    suffices ∀ k ≤ n, (X - C (node j)) ^ k ∣ P from this n le_rfl
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      obtain ⟨R, rfl⟩ := ih (by omega)
      have he := h ⟨k, hk⟩
      rw [jet_diagonal] at he
      have hr : R.eval (node j) = 0 := (mul_eq_zero.mp he).resolve_left (by positivity)
      obtain ⟨S, hs⟩ := dvd_iff_isRoot.mpr (show R.IsRoot (node j) from hr)
      exact ⟨S, by rw [hs, pow_succ, mul_assoc]⟩
  · rintro ⟨R, rfl⟩ i
    exact jet_lower n j R n i i.isLt

/-- Branch polynomials describing a column. -/
def Represents (v : Space n) (f : Fin 3 → ℤ[X]) : Prop :=
  ∀ i j, v (i, j) = jet n (f j) (i, j)

variable {n} {v w : Space n} {f g : Fin 3 → ℤ[X]}

theorem Represents.add (hv : Represents n v f) (hw : Represents n w g) :
    Represents n (v + w) (fun j => f j + g j) := by
  intro i j
  rw [Pi.add_apply, hv, hw, jet_add, Pi.add_apply]

theorem Represents.scale (hv : Represents n v f) (a : ℤ) :
    Represents n (a • v) (fun j => C a * f j) := by
  intro i j
  rw [jet_scale, Pi.smul_apply, Pi.smul_apply, hv]

theorem Represents.step (hv : Represents n v f) (a : ℤ) :
    Represents n (translate n v - (a + 1) • v) (fun j => (X - C a) * f j) := by
  intro i j
  rw [jet_step]
  unfold Represents at hv
  simp only [translate, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, hv]

theorem Represents.congr (hv : Represents n v f) (hg : ∀ j, f j = g j) :
    Represents n v g := fun i j => (hv i j).trans (by rw [hg])

theorem Represents.eq_iff (hv : Represents n v f) (hw : Represents n w g) :
    v = w ↔ ∀ j, (X - C (node j)) ^ n ∣ f j - g j := by
  unfold Represents at hv hw
  simp only [← jet_iff, jet_sub, Pi.sub_apply, sub_eq_zero, ← hv, ← hw]
  exact ⟨by rintro rfl; simp, fun h => _root_.funext fun ⟨i, j⟩ => h j i⟩

variable (n : ℕ) (h : ℤ)

theorem represents_column (u : Fin 3) (x : ℕ) :
    Represents n (column n h u x) (fun j => C (weight h u j) * (X + 1) ^ x) := by
  induction x with
  | zero =>
    intro i j
    rw [pow_zero, jet_scale, Pi.smul_apply]
    simp [jet, column, show weight 0 0 j = 1 by rfl, mul_comm]
  | succ x ih =>
    have ht := ih.step (-1)
    simp only [neg_add_cancel, zero_smul, sub_zero, translate_column] at ht
    exact ht.congr fun j => by rw [pow_succ]; simp; ring

def act (P : ℤ[X]) (v : lattice n h) : lattice n h := aeval (step n h 0) P v

theorem act_add (P R : ℤ[X]) (v : lattice n h) :
    act n h (P + R) v = act n h P v + act n h R v := by simp [act]

theorem act_scale (a : ℤ) (P : ℤ[X]) (v : lattice n h) :
    act n h (C a * P) v = a • act n h P v := by simp [act]

theorem act_mul (P R : ℤ[X]) (v : lattice n h) :
    act n h (P * R) v = act n h P (act n h R v) := by simp [act]

theorem act_pow (k : ℕ) (v : lattice n h) :
    act n h (X ^ k) v = (step n h 0 ^ k) v := by simp [act]

theorem act_rep {f : Fin 3 → ℤ[X]} {v : lattice n h} (hv : Represents n v.val f)
    (P : ℤ[X]) : Represents n (act n h P v).val (fun j => P * f j) := by
  induction P using Polynomial.induction_on with
  | C a => simpa [act] using hv.scale a
  | add P R hp hr =>
    rw [act_add]
    exact (hp.add hr).congr fun _ => (add_mul ..).symm
  | monomial k a ih =>
    rw [pow_succ', mul_left_comm, act_mul,
      show ∀ w, act n h X w = step n h 0 w by intro w; simp [act]]
    have hs := ih.step 0
    exact hs.congr fun _ => by simp [mul_assoc]

theorem act_generator (u : Fin 3) (P : ℤ[X]) :
    Represents n (act n h P (generator n h u 0)).val
      (fun j => C (weight h u j) * P) := by
  exact (act_rep n h (v := generator n h u 0) (represents_column n h u 0) P).congr
    fun j => by rw [pow_zero, mul_one, mul_comm]

theorem act_value_zero (P : ℤ[X]) :
    reduce n h (act n h P (generator n h 0 0)) = 0 := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [show act n h (C a) (generator n h 0 0) = a • generator n h 0 0 by simp [act],
      map_smul, ← residue, residue_zero]
    exact smul_zero a
  | add P R hp hr => rw [act_add, map_add, hp, hr, add_zero]
  | monomial k a ih =>
    rw [pow_succ', mul_left_comm, act_mul,
      show ∀ w, act n h X w = (step n h 0 ^ 1) w by intro w; simp [act],
      step_pow_reduce, ih, map_zero]

theorem value_rep (P : ℤ[X]) :
    Represents n (act n h P (generator n h 0 0)).val (fun _ => P) :=
  (act_generator n h 0 P).congr fun _ => by simp [weight]

def marked (h : ℤ) (P A B : ℤ[X]) (j : Fin 3) : ℤ[X] :=
  P + C (weight h 1 j) * A + C (weight h 2 j) * B

private theorem lattice_rep (v : lattice n h) :
    ∃ P A B, Represents n v.val (marked h P A B) := by
  induction v using generator_induction n h with
  | hg u x =>
    let T : ℤ[X] := (X + 1) ^ x
    fin_cases u
    · exact ⟨T, 0, 0, (represents_column n h 0 x).congr fun _ => by simp [T, marked, weight]⟩
    · exact ⟨0, T, 0, (represents_column n h 1 x).congr fun _ => by simp [T, marked]⟩
    · exact ⟨0, 0, T, (represents_column n h 2 x).congr fun _ => by simp [T, marked]⟩
  | hz => exact ⟨0, 0, 0, fun i j => by simp [marked, jet]⟩
  | ha v w hv hw =>
    obtain ⟨P, A, B, hv⟩ := hv
    obtain ⟨R, D, E, hw⟩ := hw
    exact ⟨P + R, A + D, B + E, (hv.add hw).congr fun j => by unfold marked; ring⟩
  | hs c v hv =>
    obtain ⟨P, A, B, hv⟩ := hv
    exact ⟨C c * P, C c * A, C c * B, (hv.scale c).congr fun j => by unfold marked; ring⟩

theorem relation_rep (v : lattice n h) (hv : reduce n h v = 0) :
    ∃ P A B, Represents n v.val (marked h P (C 2 * A) (C 2 * B)) := by
  change Submodule.Quotient.mk (p := relations n h) v = 0 at hv
  rw [Quotient.mk_eq_zero, relations, Submodule.mem_sup] at hv
  obtain ⟨u, hu, w, hw, rfl⟩ := hv
  have h₀ : ∃ P, Represents n u.val (fun _ => P) := by
    induction hu using span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      exact ⟨(X + 1) ^ x, (represents_column n h 0 x).congr fun _ => by simp [weight]⟩
    | zero => exact ⟨0, fun i j => by simp [jet]⟩
    | add v w _ _ hv hw =>
      obtain ⟨P, hp⟩ := hv
      obtain ⟨R, hr⟩ := hw
      exact ⟨P + R, hp.add hr⟩
    | smul a v _ hv =>
      obtain ⟨P, hp⟩ := hv
      exact ⟨C a * P, hp.scale a⟩
  have h₂ : ∃ z, w = z + z := by
    induction hw using span_induction with
    | mem v hv => obtain ⟨z, rfl⟩ := hv; exact ⟨z, rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨z, rfl⟩ := hv
      obtain ⟨y, rfl⟩ := hw
      exact ⟨z + y, by abel⟩
    | smul a v _ hv =>
      obtain ⟨z, rfl⟩ := hv
      exact ⟨a • z, smul_add ..⟩
  obtain ⟨P, hp⟩ := h₀
  obtain ⟨z, rfl⟩ := h₂
  obtain ⟨R, A, B, hz⟩ := lattice_rep n h z
  exact ⟨P + 2 * R, A, B, (hp.add (hz.add hz)).congr fun j => by simp only [marked, C_ofNat]; ring⟩

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
