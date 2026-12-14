import Max.Generated.DyadicMinorSource
import Max.Arithmetic.MinorResidues

/-!
# Captured streaming test for one bit of determinant loss

A pattern encodes a set of rows. The producer supplies exact pole
classifications. Concatenation preserves the common support, whereas
a direct sum spends the allowance on disjoint rows.
-/

namespace Max.Arithmetic.DyadicMinorCapture

open Aeneas Aeneas.Std Result MaxDyadicMinorSource.dyadic_minor
open MinorDenominators MinorResidues Matrix

set_option autoImplicit false

def rows (w : U128) : Set (Fin 128) := {i | w.bv.getLsbD i.val}

private theorem rows_injective : Function.Injective rows := by
  intro a b h
  rw [UScalar.eq_equiv]
  change a.bv.toNat = b.bv.toNat
  rw [BitVec.toNat_inj]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq := Set.ext_iff.mp h ⟨i,hi⟩
  exact Bool.eq_iff_iff.mpr eq

private theorem rows_zero : rows 0#u128 = ∅ := by
  ext i
  change (0#128).getLsbD i.val = true ↔ False
  simp

private def Allows (s : Set (Fin 128)) : DyadicMinors → Prop
  | .Pattern w => w = 0#u128 ∨ rows w = s
  | .Excess => False

variable {ι κ μ ν : Type*}

/-- Test against every proposed pivot, including the empty support. -/
def Summary (A : Matrix (Fin 128) κ ℚ) (d : DyadicMinors) : Prop :=
  ∀ s, Fits A s ↔ Allows s d

theorem empty (A : Matrix (Fin 128) Empty ℚ) : Summary A (.Pattern 0#u128) := by
  intro s
  simp [Fits, Allows]

theorem pattern (v : Fin 128 → ℚ) (w : U128) (le : ∀ i, -1 ≤ padicValRat 2 (v i))
    (bits : ∀ i : Fin 128, w.bv.getLsbD i.val = true ↔ padicValRat 2 (v i) = -1) :
    Summary (replicateCol Unit v) (.Pattern w) := by
  have eq (j : Unit) : support (replicateCol Unit v) j = rows w :=
    Set.ext fun i => (bits i).symm
  intro s
  simp only [Fits, replicateCol_apply, le, implies_true, true_and, eq, Allows,
    ← rows_zero, rows_injective.eq_iff, forall_const]

theorem deep (v : Fin 128 → ℚ) (i : Fin 128) (h : padicValRat 2 (v i) < -1) :
    Summary (replicateCol Unit v) .Excess :=
  fun _ => ⟨fun ok => (not_le.mpr h) (ok.1 i ()), False.elim⟩

def append (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ) : Matrix ι (κ ⊕ ν) ℚ :=
  Matrix.of fun i => Sum.elim (A i) (B i)

private theorem append_fits (A : Matrix ι κ ℚ) (B : Matrix ι ν ℚ) (s : Set ι) :
    Fits (append A B) s ↔ Fits A s ∧ Fits B s := by
  simp only [Fits, support, append, of_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr, forall_and]
  tauto

private theorem merge_allows (a b : DyadicMinors) :
    ∃ d, a.merge b = ok d ∧ ∀ s, Allows s d ↔ Allows s a ∧ Allows s b := by
  cases a <;> cases b <;> simp only [DyadicMinors.merge] <;>
    (try split_ifs) <;> refine ⟨_,rfl,fun s => ?_⟩ <;> simp_all [Allows]
  grind [rows_injective.eq_iff]

theorem merge {A : Matrix (Fin 128) κ ℚ} {B : Matrix (Fin 128) ν ℚ}
    {a b : DyadicMinors} (ha : Summary A a) (hb : Summary B b) :
    ∃ d, a.merge b = ok d ∧ Summary (append A B) d := by
  obtain ⟨d,run,h⟩ := merge_allows a b
  exact ⟨d,run,fun s => by rw [append_fits, ha, hb, h]⟩

/-- Both tests are exact, including rejection at the larger budget. -/
def Classifies (A : Matrix ι κ ℚ) (l : MinorLoss) : Prop :=
  (Bounded 2 0 A ↔ l = .Zero) ∧ (Bounded 2 1 A ↔ l ≠ .AtLeastTwo)

theorem loss {A : Matrix (Fin 128) κ ℚ} {d : DyadicMinors} (h : Summary A d) :
    ∃ l, d.loss = ok l ∧ Classifies A l := by
  unfold Summary at h
  simp only [Classifies, integral, one, h]
  cases d with
  | Excess => exact ⟨.AtLeastTwo,rfl,by simp [Allows]⟩
  | Pattern w =>
    by_cases z : w = 0#u128
    · subst w
      exact ⟨.Zero,rfl,by simp [Allows]⟩
    refine ⟨.One, ?_, by simp [Allows, z, ← rows_zero, rows_injective.eq_iff]⟩
    simp only [DyadicMinors.loss]
    split
    · contradiction
    rfl

theorem direct_sum {A : Matrix ι κ ℚ} {B : Matrix μ ν ℚ}
    {a b : MinorLoss} (ha : Classifies A a) (hb : Classifies B b) :
    ∃ l, a.direct_sum b = ok l ∧ Classifies (fromBlocks A 0 0 B) l := by
  simp only [Classifies, blocks_zero, blocks_one, ha.1, ha.2, hb.1, hb.2]
  cases a <;> cases b <;> exact ⟨_,rfl,by simp⟩

end Max.Arithmetic.DyadicMinorCapture
