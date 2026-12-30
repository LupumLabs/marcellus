import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaSystem
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPattern

/-! # Global price for isolated positions admitting live square laws

Accounting includes at most b observations at reference sites, even
when a reference is never used. The original positions may have
arbitrary orders of contact. The count applies to every subset on
which the interpolation identities and denominator guards hold.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaPrice

open HeightApolloniusFormula HeightApolloniusFormulaCount HeightApolloniusOrientation
open HeightApolloniusFormulaSystem HeightApolloniusPattern Finset

set_option autoImplicit false
noncomputable section
open scoped Classical

variable {n b d e : ℕ} {p : Fin n → Space} {F : Frame n b d} {T : Finset Space}
  {I : Type*} [Fintype I] {G : I → Space → ℝ}

def bound (n b d e : ℕ) := b + chambers n d * cap n b d e

theorem cells (h : ∀ i, Built p e (G i)) (off : ∀ t ∈ T, Off p t)
    (ok : ∀ t ∈ T, Off F.ref t) (den : ∀ t ∈ T, Live F t) (laws : ∀ t ∈ T, Law F p t)
    (iso : ∀ t ∈ T, Isolated G t) : T.card ≤ chambers n d * cap n b d e := by
  have count := signs (F := F) (S := T)
    (fun t ht i => (positive (laws t ht) (den t ht) (off t ht) i).1)
  let A := T.image (label F)
  have small (σ) : (T.filter fun y => label F y = σ).card ≤ cap n b d e := by
    refine cell (F := F) (σ := σ) h (fun y hy => ok y (mem_filter.mp hy).1) ?_
      (fun y hy => iso y (mem_filter.mp hy).1)
    intro y hy
    obtain ⟨ht,eq⟩ := mem_filter.mp hy
    exact ⟨off _ ht,den _ ht,eq,laws _ ht⟩
  calc
    _ = ∑ σ ∈ A, (T.filter fun y => label F y = σ).card := card_eq_sum_card_image _ _
    _ ≤ ∑ _σ ∈ A, cap n b d e := sum_le_sum (fun σ _ => small σ)
    _ ≤ _ := by simpa [A] using Nat.mul_le_mul_right (cap n b d e) count

theorem finite (h : ∀ i, Built p e (G i)) (off : ∀ t ∈ T, Off p t)
    (den : ∀ t ∈ T, Live F t) (laws : ∀ t ∈ T, Law F p t)
    (iso : ∀ t ∈ T, Isolated G t) : T.card ≤ bound n b d e := by
  let A := T.filter (Off F.ref)
  let B := univ.image F.ref
  have cover : T ⊆ B ∪ A := by
    intro t ht
    by_cases ok : Off F.ref t
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,ok⟩)
    unfold Off at ok
    push Not at ok
    obtain ⟨i,eq⟩ := ok
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)
  have cost : B.card ≤ b := by simpa [B] using (card_image_le (f := F.ref) (s := univ))
  have sub : A ⊆ T := filter_subset _ _
  have pay := cells (T := A) (F := F) h (fun t ht => off t (sub ht))
    (fun _ ht => (mem_filter.mp ht).2) (fun t ht => den t (sub ht))
    (fun t ht => laws t (sub ht)) (fun t ht => iso t (sub ht))
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add cost pay))

theorem count {S : Set Space} (h : ∀ i, Built p e (G i)) (off : ∀ t ∈ S, Off p t)
    (den : ∀ t ∈ S, Live F t) (laws : ∀ t ∈ S, Law F p t)
    (iso : ∀ t ∈ S, Isolated G t) : S.encard ≤ bound n b d e := by
  by_contra! large
  have low := (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr large
  rw [← Nat.cast_one (R := ℕ∞),← Nat.cast_add] at low
  obtain ⟨V,sub,len⟩ := Set.exists_subset_encard_eq low
  have fin := Set.finite_of_encard_eq_coe len
  have hit : (fin.toFinset : Set Space) ⊆ S := by simpa using sub
  have pay := finite h (fun y hy => off y (hit hy)) (fun y hy => den y (hit hy))
    (fun y hy => laws y (hit hy)) (fun y hy => iso y (hit hy))
  rw [fin.encard_eq_coe_toFinset_card] at len
  exact (Nat.not_succ_le_self _) ((Nat.cast_injective (R := ℕ∞) len).symm.trans_le pay)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusFormulaPrice
