import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-! # How far must a large count spread under single changes of sign?

Write F(s) for a nonnegative population after changing the signs in s.
Only edges adding a fresh index are used. If at most k copies of F(s)
are lost in total on these edges, layer d carries at least
choose(n−k,d) F(∅). This saves the entire binomial sum and remains valid
when a small set of changes destroys the whole population.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Cube

open Finset

set_option autoImplicit false
noncomputable section

variable {n k d : ℕ}

abbrev Vertex (n : ℕ) := Finset (Fin n)

def layer (F : Vertex n → ℕ) (d : ℕ) : ℕ :=
  ∑ s ∈ powersetCard d univ, F s

/-- Losses use truncated subtraction. An increase elsewhere has no cost. -/
def loss (F : Vertex n → ℕ) (s : Vertex n) : ℕ :=
  ∑ i ∈ sᶜ, (F s - F (insert i s))

def Retains (F : Vertex n → ℕ) (k : ℕ) : Prop :=
  ∀ s, s.card < n-k → (n-k-s.card) * F s ≤ ∑ i ∈ sᶜ, F (insert i s)

variable {F : Vertex n → ℕ}

theorem retain (h : ∀ s, s.card < n-k → loss F s ≤ k * F s) : Retains F k := by
  intro s hs
  have edge : (∑ _i ∈ sᶜ, F s) ≤ (∑ i ∈ sᶜ, F (insert i s)) + loss F s := by
    unfold loss
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by omega
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_compl,Fintype.card_fin] at edge
  have eq : n-s.card = n-k-s.card+k := by omega
  rw [eq,add_mul] at edge
  exact Nat.le_of_add_le_add_right (edge.trans (Nat.add_le_add_left (h s hs) _))

/-- The outward endpoints on layer d count each vertex on layer d+1 exactly d+1 times. -/
theorem outward (F : Vertex n → ℕ) (d : ℕ) :
    (∑ s ∈ powersetCard d univ, ∑ i ∈ sᶜ, F (insert i s)) = (d+1) * layer F (d+1) := by
  have eq : (d+1) * layer F (d+1) =
      ∑ s ∈ powersetCard (d+1) univ, ∑ _i ∈ s, F s := by
    rw [layer,mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,(mem_powersetCard.mp hs).2]
  rw [eq]
  let E := fun (s : Vertex n) => sᶜ
  let D := fun (s : Vertex n) => s
  rw [← sum_sigma _ E (fun a => F (insert a.2 a.1)),← sum_sigma _ D (fun a => F a.1)]
  refine sum_nbij' (fun a => ⟨insert a.2 a.1,a.2⟩) (fun a => ⟨a.1.erase a.2,a.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨s,i⟩ h
    obtain ⟨a,b⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      (card_insert_of_notMem (mem_compl.mp b)).trans (congrArg (·+1) (mem_powersetCard.mp a).2)⟩,
      mem_insert_self _ _⟩
  · rintro ⟨s,i⟩ h
    obtain ⟨a,b⟩ := mem_sigma.mp h
    change i ∈ s at b
    apply mem_sigma.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_compl.mpr (notMem_erase i s)⟩
    change (s.erase i).card = d
    rw [card_erase_of_mem b,(mem_powersetCard.mp a).2,Nat.add_sub_cancel]
  · rintro ⟨s,i⟩ h
    have b : i ∉ s := mem_compl.mp (mem_sigma.mp h).2
    simp [b]
  rintro ⟨s,i⟩ h
  have b : i ∈ s := (mem_sigma.mp h).2
  simp [insert_erase b]

theorem step (h : Retains F k) (hd : d < n-k) :
    (n-k-d) * layer F d ≤ (d+1) * layer F (d+1) := by
  rw [← outward,layer,mul_sum]
  refine sum_le_sum fun s hs => ?_
  have e := (mem_powersetCard.mp hs).2
  exact e ▸ h s (by rwa [e])

theorem spread (h : Retains F k) (hd : d ≤ n-k) :
    (n-k).choose d * F ∅ ≤ layer F d := by
  induction d with
  | zero => simp [layer]
  | succ d ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
    calc
      _ = ((n-k).choose (d+1) * (d+1)) * F ∅ := by
        rw [Nat.succ_eq_add_one]
        ring
      _ = (n-k-d) * ((n-k).choose d * F ∅) := by
        rw [Nat.choose_succ_right_eq]
        ring
      _ ≤ _ := (Nat.mul_le_mul_left _ (ih (by omega))).trans (step h hd)

/-- Losing k independent directions incurs a factor 2^k relative to the average. -/
theorem total (h : Retains F k) : 2^(n-k) * F ∅ ≤ ∑ s, F s := by
  rw [← powerset_univ,sum_powerset,card_univ,Fintype.card_fin,
    ← Nat.sum_range_choose,sum_mul]
  refine (sum_le_sum fun d hd => spread h (Nat.le_of_lt_succ (mem_range.mp hd))).trans ?_
  exact sum_le_sum_of_subset (range_mono (by omega))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Cube
