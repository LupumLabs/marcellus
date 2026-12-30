import Navier.LayoutCapture.Offset

/-! A padded address is data exactly when none of its digits is a ghost.
The dense specialization occupies the whole cell block. -/

namespace Navier.LayoutCapture

open Aeneas Aeneas.Std Result WP NavierLayoutCapture geometry

set_option autoImplicit false

variable {d : Usize} (c x : Axes d)

def places (g i : ℕ) := ((c.val.drop i).map fun n => n.val + 2 * g).prod

def extract (g a i : ℕ) := a / places c g (i+1) % radix c g i

def Data (g a : ℕ) : Prop :=
  a < places c g 0 ∧ ∀ i < d.val, g ≤ extract c g a i ∧ extract c g a i < digit c i + g

theorem places_step (g i : ℕ) (live : i < d.val) :
    places c g i = places c g (i+1) * radix c g i := by
  have fit : i < c.val.length := by rwa [Std.Array.length_eq]
  rw [places, List.drop_eq_getElem_cons fit, List.map_cons, List.prod_cons,
    Nat.mul_comm, radix, digit, getElem!_pos c.val i fit]
  rfl

theorem places_end (g : ℕ) : places c g d.val = 1 := by
  simp [places]

theorem padded_places (i : ℕ) : places c 1 i = suffix c i := rfl

theorem dense_data (a : ℕ) (positive : ∀ i < d.val, 0 < digit c i) :
    Data c 0 a ↔ a < (c.val.map UScalar.val).prod := by
  have eq : places c 0 0 = (c.val.map UScalar.val).prod := by simp [places]
  refine ⟨fun h => eq ▸ h.1, fun small => ⟨eq.symm ▸ small, ?_⟩⟩
  intro i hi
  exact ⟨Nat.zero_le _, Nat.mod_lt _ (positive i hi)⟩

variable {c x}

theorem legal (inside : Inside c x) (g i : ℕ) (hi : i < d.val) :
    position x g i < radix c g i := by
  have := inside i hi
  unfold position radix
  omega

theorem prefix_quotient (inside : Inside c x) (g i : ℕ) (hi : i ≤ d.val) :
    rank c x g d.val / places c g i = rank c x g i := by
  induction hi using Nat.decreasingInduction with
  | self => rw [places_end, Nat.div_one]
  | of_succ i live ih =>
    have below := legal inside g i live
    rw [places_step c g i live, ← Nat.div_div_eq_div_mul, ih]
    change (rank c x g i * radix c g i + position x g i) / radix c g i = _
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt below),
      Nat.div_eq_of_lt below, zero_add]

theorem extract_rank (inside : Inside c x) (g i : ℕ) (hi : i < d.val) :
    extract c g (rank c x g d.val) i = digit x i + g := by
  rw [extract, prefix_quotient inside g _ hi]
  change (rank c x g i * radix c g i + position x g i) % radix c g i = _
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (legal inside g i hi)]
  rfl

theorem data_rank (inside : Inside c x) (g : ℕ) : Data c g (rank c x g d.val) := by
  have pos (i : ℕ) (hi : i ≤ d.val) : 0 < places c g i := by
    induction hi using Nat.decreasingInduction with
    | self => rw [places_end]; decide
    | of_succ i live ih =>
      rw [places_step c g i live]
      exact Nat.mul_pos ih (Nat.zero_lt_of_lt (legal inside g i live))
  constructor
  · exact (Nat.div_eq_zero_iff_lt (pos 0 (Nat.zero_le _))).mp
      (prefix_quotient inside g 0 (Nat.zero_le _))
  · intro i hi
    rw [extract_rank inside g i hi]
    exact ⟨Nat.le_add_left _ _, Nat.add_lt_add_right (inside i hi) _⟩

theorem rank_injective (hx : Inside c x) {y : Axes d} (hy : Inside c y) {g : ℕ}
    (same : rank c x g d.val = rank c y g d.val) : x = y := by
  apply Subtype.ext
  refine List.ext_getElem ((Std.Array.length_eq x).trans (Std.Array.length_eq y).symm) ?_
  intro i h k
  have bound : i < d.val := h.trans_eq (Std.Array.length_eq x)
  have equal := (extract_rank hx g i bound).symm.trans
    ((congrArg (fun a => extract c g a i) same).trans (extract_rank hy g i bound))
  rw [digit, digit, getElem!_pos x.val i h, getElem!_pos y.val i k] at equal
  exact UScalar.eq_of_val_eq (Nat.add_right_cancel equal)

variable {g a : ℕ}

def inverse (h : Data c g a) : Axes d :=
  ⟨List.ofFn fun i : Fin d.val => UScalar.ofNatCore (extract c g a i.val - g) (by
    have below := h.2 i.val i.isLt
    have size := c.val[i.val]!.hBounds
    unfold digit at below
    omega), by simp⟩

theorem inverse_digit (h : Data c g a) (i : ℕ) (hi : i < d.val) :
    digit (inverse h) i = extract c g a i - g := by
  have fit : i < (inverse h).val.length := by rwa [Std.Array.length_eq]
  rw [digit, getElem!_pos (inverse h).val i fit]
  simp only [inverse, List.getElem_ofFn, UScalar.ofNatCore_val_eq]

theorem inverse_inside (h : Data c g a) : Inside c (inverse h) := by
  intro i hi
  rw [inverse_digit h _ hi]
  have := h.2 i hi
  omega

theorem rank_inverse (h : Data c g a) : rank c (inverse h) g d.val = a := by
  have each (i : ℕ) (hi : i ≤ d.val) : rank c (inverse h) g i = a / places c g i := by
    induction i with
    | zero => exact (Nat.div_eq_of_lt h.1).symm
    | succ i ih =>
      have live : i < d.val := hi
      have pos : position (inverse h) g i = extract c g a i := by
        rw [position, inverse_digit h i live, Nat.sub_add_cancel (h.2 _ live).1]
      change rank c (inverse h) g i * radix c g i + position (inverse h) g i = _
      rw [pos, ih live.le, places_step c g _ live, ← Nat.div_div_eq_div_mul,
        Nat.add_comm, Nat.mul_comm, extract, Nat.mod_add_div]
  simpa only [places_end, Nat.div_one] using each d.val le_rfl

/-- The captured offset accepts exactly one logical index for each data address. -/
theorem bijection (admitted : volume c.val ≤ Usize.max) (padded : Bool) (address : ℕ) :
    Data c padded.toNat address ↔
      ∃! x, Inside c x ∧ ∃ a, offset c x padded = ok a ∧ a.val = address := by
  constructor
  · intro h
    have fits := inverse_inside h
    obtain ⟨a, run, eq, _⟩ := spec_imp_exists (offset_spec admitted fits padded)
    refine ⟨inverse h, ⟨fits, a, run, eq.trans (rank_inverse h)⟩, ?_⟩
    rintro y ⟨hy, b, call, val⟩
    have valid := offset_spec admitted hy padded
    rw [call, spec_ok] at valid
    exact rank_injective hy fits (valid.1.symm.trans (val.trans (rank_inverse h).symm))
  · rintro ⟨x, ⟨hx, a, run, val⟩, _⟩
    have valid := offset_spec admitted hx padded
    rw [run, spec_ok] at valid
    rw [← val, valid.1]
    exact data_rank hx _

end Navier.LayoutCapture
