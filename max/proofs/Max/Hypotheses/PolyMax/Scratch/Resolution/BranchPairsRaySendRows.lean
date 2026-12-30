import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendCommon
import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRayBasin

/-! # The same named rows across the whole donor list

At most five labels of the original lattice can fail the inner
height test. Any receiver has exactly 2m donors outside its own
pair. In particular no choice of a largest receiver, including a
tie, affects the conclusion.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendRows

open Electrostatics BranchCircleInverse BranchPairsMoments BranchPairsData
open SignSpread SignSpread.Graph Diagonal Filter Topology Metric Set
open BranchPairsRaySendPath
open BranchArcSystem BranchPairsDirections BranchPairsChart BranchPairsRayJet
open scoped RealInnerProductSpace ContDiff
open BranchPairsRaySendShift BranchPairsRaySendLoss BranchPairsRaySendCommon
open BranchPairsGeneric BranchPairsCount BranchPairsLattice BranchPairsRayBasin
open scoped Classical

set_option autoImplicit false
noncomputable section


variable {m : ℕ} {h ε R B δ : ℝ} {a : Data (N m)} {z : Fin (2*m) → Space}

def boundary (m : ℕ) : Finset ℤ := {0,1,-1,(m:ℤ),-(m:ℤ)}

theorem five (m : ℕ) : (boundary m).card ≤ 5 := by
  unfold boundary
  have a := Finset.card_insert_le (0:ℤ) ({1,-1,(m:ℤ),-(m:ℤ)} : Finset ℤ)
  have b := Finset.card_insert_le (1:ℤ) ({-1,(m:ℤ),-(m:ℤ)} : Finset ℤ)
  have c := Finset.card_insert_le (-1:ℤ) ({(m:ℤ),-(m:ℤ)} : Finset ℤ)
  have d := Finset.card_insert_le (m:ℤ) ({-(m:ℤ)} : Finset ℤ)
  rw [Finset.card_singleton] at d
  omega

theorem inside (hp : 0 < h) {i : Spot m} {x : Space} (good : index i ∉ boundary m)
    (near : dist x (mark h i) < h*(1/2)) : Inner m h x := by
  have bi : -(m:ℤ) ≤ index i ∧ index i ≤ (m:ℤ) := by
    rcases i with _|i|i <;> simp [index] <;> omega
  simp only [boundary,Finset.mem_insert,Finset.mem_singleton] at good
  have range : (2:ℤ) ≤ |index i| ∧ |index i|+1 ≤ (m:ℤ) := by
    rcases le_total 0 (index i) with ge|le
    · rw [abs_of_nonneg ge]; omega
    rw [abs_of_nonpos le]; omega
  have lo : (2:ℝ) ≤ |(index i:ℝ)| := by exact_mod_cast range.1
  have hi : |(index i:ℝ)|+1 ≤ m := by exact_mod_cast range.2
  have small : |axial x - h*site i| < h*(1/2) := by
    have a := abs_real_inner_le_norm Z (x-mark h i)
    rw [inner_sub_right,mark,real_inner_smul_right,real_inner_self_eq_norm_sq,
      BranchSixData.norm_Z,one_pow,mul_one,one_mul] at a
    rw [dist_eq_norm] at near
    exact a.trans_lt near
  have error := (abs_abs_sub_abs_le_abs_sub _ _).trans_lt small
  rw [site,abs_mul,abs_of_pos hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at error
  have bound := BranchPairsCount.radius hp (by norm_num : (1:ℝ)/2<1) near
  rw [dist_zero_left,mul_comm] at bound
  exact ⟨bound.le,by nlinarith [(abs_lt.mp error).1],by nlinarith [(abs_lt.mp error).2]⟩

def rowset (h : ℝ) (z : Fin (2*m) → Space) :=
  Finset.univ.filter fun j => Inner m h (z j)

theorem count (hp : 0 < h) (packet : Packet a R h (1/2)) (b : Basin a z B R h δ) :
    2*m-5 ≤ (rowset h z).card := by
  obtain ⟨f,_,all,loc⟩ := packet.locations
  have choice (j) : ∃ i, f i = z j := by
    change z j ∈ Set.range f
    rw [all]
    exact b.marked j
  choose I eq using choice
  have inj : Function.Injective I := fun i j e => b.sample.inj (by rw [← eq i,e,eq j])
  have le : (Finset.univ.filter fun j => ¬Inner m h (z j)).card ≤ 5 := by
    refine (Finset.card_le_card_of_injOn (fun j => index (I j)) ?_
      (BranchPairsLattice.injective.comp inj).injOn).trans (five m)
    intro j hj
    by_contra bad
    exact (Finset.mem_filter.mp hj).2 (eq j ▸ inside hp bad (loc _))
  have equal := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun j => Inner m h (z j))
  rw [Finset.card_univ,Fintype.card_fin] at equal
  unfold rowset
  omega

def donors (j : Fin (N m)) :=
  Finset.univ.filter fun i => slot i ≠ slot j

theorem total (j : Fin (N m)) : (donors j).card = 2*m := by
  have ex : (Finset.univ.filter fun i => ¬slot i ≠ slot j) =
      ({label (slot j) 0,label (slot j) 1} : Finset (Fin (N m))) := by
    ext i
    obtain ⟨x,k,rfl⟩ := labels i
    have eq : slot (label x k) = x := by simp [slot,label]
    rw [Finset.mem_filter,eq]
    fin_cases k <;> simp [label,Prod.ext_iff]
  have ne : label (slot j) 0 ≠ label (slot j) 1 := by simp [label]
  have eq := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i => slot i ≠ slot j)
  rw [ex,Finset.card_pair ne,Finset.card_univ,Fintype.card_fin] at eq
  unfold donors
  change (Finset.univ.filter fun i => slot i ≠ slot j).card + 2 = (m+1)*2 at eq
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchPairsRaySendRows
