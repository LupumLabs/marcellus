import Max.Hypotheses.PolyMax.Scratch.Resolution.Budget
import Mathlib.Data.Set.Card.Arithmetic

/-! # A lower bound on the population of a ranked occupied component

For either the Strahler fee or the ceiling logarithm in base at least
three, a rank r node contains at least 2^r distinct equilibria. This
uses the occupied tree throughout. It does not apply to a forest that
retains dead ends with approximate solutions only. A ceiling logarithm
in base two would also be inappropriate, since three children could
then already incur a fee of two.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCount

open Electrostatics Component Tree Set

set_option autoImplicit false
noncomputable section

/-- A charge of s units is supported by at least 2^s children. -/
def Supported (fee : ℕ → ℕ) : Prop := ∀ i, 0 < i → 2^(fee i) ≤ i

theorem strahler : Supported Strahler.fee := by
  intro i hi
  unfold Strahler.fee
  split <;> norm_num <;> omega

private theorem grow (k B : ℕ) (hb : 3 ≤ B) : 2^(k+1) ≤ B^k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ 2 (k+1),pow_succ B k]
    nlinarith [Nat.one_le_pow k B (by omega),Nat.mul_le_mul_left (B^k) hb]

theorem logarithm {B : ℕ} (hb : 3 ≤ B) : Supported (Nat.clog B) := by
  intro i hi
  cases eq : Nat.clog B i with
  | zero => exact hi
  | succ k =>
    have h : B^k < i := Nat.pow_lt_of_lt_clog (by omega)
    exact (grow k B hb).trans h

variable {n j : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
variable {A : Set Space} {active : ∃ i, q i ≠ 0} {fee : ℕ → ℕ}

/-- Observation set for the occupied tree. -/
def roots (p : Fin n → Space) (q : Fin n → ℝ) := {x | Equilibrium p q x}

theorem witness (a : A ∈ nodes p active (roots p q) j) : (A ∩ roots p q).Nonempty := by
  obtain ⟨x,⟨h,hx⟩,rfl⟩ := (member p active (roots p q)).mp a
  exact ⟨x,mem_connectedComponentIn (core_small active hx),h⟩

theorem child_exists (a : A ∈ nodes p active (roots p q) j) :
    (children p active (roots p q) j A).Nonempty := by
  obtain ⟨x,hx,root⟩ := witness a
  rw [label p active (roots p q) a hx]
  exact ⟨_,(edge p active (roots p q)).mpr
    ⟨(member p active (roots p q)).mpr ⟨x,⟨root,root_core active root⟩,rfl⟩,
      connectedComponentIn_mono _ (small_anti active (Nat.le_succ _))⟩⟩

theorem sum_le {s : Finset (Set Space)} (sub : s ⊆ children p active (roots p q) j A) :
    ∑ B ∈ s, (B ∩ roots p q).encard ≤ (A ∩ roots p q).encard := by
  have disj : (s : Set (Set Space)).PairwiseDisjoint fun B => B ∩ roots p q := by
    intro B hb D hd ne
    apply disjoint_left.mpr
    intro x h k
    have b := ((edge p active (roots p q)).mp (sub hb)).1
    have d := ((edge p active (roots p q)).mp (sub hd)).1
    exact ne ((label p active _ b h.1).trans (label p active _ d k.1).symm)
  have le : (⋃ B ∈ (s : Set (Set Space)), B ∩ roots p q) ⊆ A ∩ roots p q := by
    intro x hx
    obtain ⟨B,hb,hx⟩ := mem_iUnion₂.mp hx
    exact ⟨((edge p active _).mp (sub hb)).2 hx.1,hx.2⟩
  have bound := encard_le_encard le
  rw [s.finite_toSet.encard_biUnion disj,finsum_mem_eq_finite_toFinset_sum _ s.finite_toSet]
    at bound
  simpa using bound

/-- No finiteness or simplicity assumption on the actual root set is needed. -/
theorem lower (pay : Supported fee) (a : A ∈ nodes p active (roots p q) j) (d : ℕ) :
    ↑(2 ^ rank fee (children p active (roots p q)) d j A : ℕ) ≤
      (A ∩ roots p q).encard := by
  induction d generalizing j A with
  | zero => simpa [rank] using one_le_encard_iff_nonempty.mpr (witness a)
  | succ d ih =>
    let C := children p active (roots p q)
    let r := rank fee C d (j+1)
    obtain ⟨B,hb,hmax⟩ := Finset.exists_mem_eq_sup (C j A) (child_exists a)
      (fun B => r B + fee (above (C j A) r (r B)))
    let s := (C j A).filter fun D => r B ≤ r D
    have pos : 0 < s.card := Finset.card_pos.mpr ⟨B,Finset.mem_filter.mpr ⟨hb,le_rfl⟩⟩
    have eq : rank fee C (d+1) j A = r B + fee s.card := hmax
    rw [eq,pow_add]
    calc
      _ ≤ ↑(2^(r B) * s.card : ℕ) :=
        ENat.coe_le_coe.mpr (Nat.mul_le_mul_left _ (pay _ pos))
      _ = ∑ _ ∈ s, (↑(2^(r B) : ℕ) : ℕ∞) := by
        rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,mul_comm]
      _ ≤ ∑ D ∈ s, (D ∩ roots p q).encard := by
        apply Finset.sum_le_sum
        intro D hd
        obtain ⟨mem,le⟩ := Finset.mem_filter.mp hd
        exact (ENat.coe_le_coe.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) le)).trans
          (ih ((edge p active _).mp mem).1)
      _ ≤ _ := sum_le (active := active) (j := j) (Finset.filter_subset _ _)

theorem two (pay : Supported fee) (a : A ∈ nodes p active (roots p q) j)
    (small : (A ∩ roots p q).encard ≤ 2) (d : ℕ) :
    rank fee (children p active (roots p q)) d j A ≤ 1 := by
  have le := (lower pay a d).trans small
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (ENat.coe_le_coe.mp (by simpa using le))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchCount
