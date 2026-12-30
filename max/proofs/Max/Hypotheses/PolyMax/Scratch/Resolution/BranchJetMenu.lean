import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetPrice

/-! # The finite real menu of differential section tests

All four entries of a frame can be taken from a single prescribed grid
inside [1/2,1]. Every active order passes some test with finite price.
The size of that price remains a measured hypothesis.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetMenu

open Finset BranchJetFrame BranchJetResultant BranchJetMeasure BranchJetPrimitive
open BranchJetPrice

set_option autoImplicit false
noncomputable section

variable {k n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {c : Space} {r D : ℝ}

def OnGrid (S : Finset ℝ) (F : Frame) : Prop :=
  (∀ i, F.a i ∈ S) ∧ (∀ i, F.b i ∈ S)

theorem menu (off : ∀ i, c ≠ p i) (hk : 0 < k) (nz : 0 < amp p q c r k)
    {S : Finset ℝ} (sub : (S:Set ℝ) ⊆ Set.Icc (1/2) 1) (big : 2*(k+1)^2+1 < S.card) :
    ∃ F B, OnGrid S F ∧ Pair p q c r k F B := by
  have hs : k+1 < S.card := by nlinarith
  obtain ⟨a,b,B,sa,sb,_,pair⟩ := grid hk (homogeneous ..)
    (free off hk (active.mp nz)) hs big
  have small (x) (h : x ∈ S) : |x| ≤ 1 :=
    abs_le.mpr ⟨(by norm_num : -(1:ℝ) ≤ 1/2).trans (sub h).1,(sub h).2⟩
  let F : Frame := ⟨a,b,fun i => small _ (sa i),fun i => small _ (sb i),
    (sub (sb 0)).1.trans (le_abs_self _)⟩
  exact ⟨F,B,⟨sa,sb⟩,pair⟩

/-- Dimensionless conditioning tested only at the centre and radius one. -/
def Priced (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (k : ℕ) (D : ℝ) : Prop :=
  ∃ F B, Pair p q c 1 k F B ∧ B * (192^k * amp p q c 1 k) ≤ D

def Measured (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (m : ℕ) (D : ℝ) : Prop :=
  ∀ k ≤ m, 0 < k → 0 < amp p q c 1 k → Priced p q c k D

theorem finite (off : ∀ i, c ≠ p i) (q : Fin n → ℝ) (m : ℕ) :
    ∃ D, 1 ≤ D ∧ Measured p q c m D := by
  obtain ⟨S,sub,card⟩ := (Set.Icc_infinite (show (1:ℝ)/2 < 1 by norm_num)).exists_subset_card_eq
    (2*(m+1)^2+2)
  have ex (k : ℕ) : ∃ d : ℝ, 0 ≤ d ∧
      (k ≤ m → 0 < k → 0 < amp p q c 1 k → Priced p q c k d) := by
    by_cases h : k ≤ m ∧ 0 < k ∧ 0 < amp p q c 1 k
    · have big : 2*(k+1)^2+1 < S.card := by
        have le : (k+1)^2 ≤ (m+1)^2 := by gcongr; exact h.1
        omega
      obtain ⟨F,B,_,pair⟩ := menu off h.2.1 h.2.2 sub big
      have bp : 0 ≤ B := Resolves.nonneg pair
      exact ⟨B * (192^k * amp p q c 1 k),mul_nonneg bp (mul_nonneg (by positivity) h.2.2.le),
        fun _ _ _ => ⟨F,B,pair,le_rfl⟩⟩
    exact ⟨0,le_rfl,fun le hk hz => False.elim (h ⟨le,hk,hz⟩)⟩
  choose d nn good using ex
  refine ⟨1 + ∑ k ∈ range (m+1), d k,le_add_of_nonneg_right (sum_nonneg fun k _ => nn k),?_⟩
  intro k km hk nz
  obtain ⟨F,B,pair,price⟩ := good k km hk nz
  exact ⟨F,B,pair,price.trans ((single_le_sum (fun j _ => nn j)
    (mem_range.mpr (Nat.lt_succ_of_le km))).trans (le_add_of_nonneg_left zero_le_one))⟩

theorem scaled (h : Priced p q c k D) (rp : 0 < r) :
    ∃ F B, Pair p q c r k F B ∧ B * amp p q c (192*r) k ≤ D := by
  obtain ⟨F,B,pair,bd⟩ := h
  refine ⟨F,B/r^k,at_radius pair rp,?_⟩
  have e := BranchJetMeasure.scale p q c 1 (show 0 ≤ 192*r by positivity) k
  rw [mul_one,mul_pow] at e
  rw [e]
  apply le_trans _ bd
  field_simp
  exact le_rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetMenu
