import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusMissing

/-! # Counting regular roots with dependent distance square classes

On any actual sample with b reference radii, source-by-source
rational squares of degree d cost at most a polynomial factor in
n, b and d beyond 2^b. The laws need only hold on the sample. With
live denominators no coprimality is needed. Otherwise primitive
cleared relations suffice and incur an additive polynomial cost.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCompression

open Electrostatics HeightApolloniusOrientation HeightApolloniusMissing
open HeightApolloniusCoprime HeightApolloniusThin Set

set_option autoImplicit false
noncomputable section

variable {n b d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {F : Frame n b d} {S : Set Space}

def bound (n b d : ℕ) :=
  HeightApolloniusPattern.budget n b d + (b+n*price d n 0)

theorem live (h : ∀ y ∈ S, Live F y) (law : ∀ y ∈ S, Law F p y)
    (root : ∀ y ∈ S, Nondegenerate p q y) :
    S.encard ≤ HeightApolloniusPattern.budget n b d := by
  by_contra! large
  have low := (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr large
  rw [← Nat.cast_one (R := ℕ∞),← Nat.cast_add] at low
  obtain ⟨T,sub,size⟩ := exists_subset_encard_eq low
  have fin := finite_of_encard_eq_coe size
  have hit : (fin.toFinset : Set Space) ⊆ S := by simpa using sub
  have cap := HeightApolloniusPattern.all (fun y hy => h y (hit hy))
    (fun y hy => law y (hit hy)) (fun y hy => root y (hit hy))
  have paid : T.encard ≤ HeightApolloniusPattern.budget n b d := by
    rw [← fin.coe_toFinset,encard_coe_eq_coe_finsetCard]
    exact_mod_cast cap
  rw [size] at paid
  exact (Nat.not_succ_le_self _) (Nat.cast_le.mp paid)

theorem regular (red : Primitive F) (law : ∀ y ∈ S, Law F p y)
    (root : ∀ y ∈ S, Nondegenerate p q y) : S.encard ≤ bound n b d := by
  have pop : Population p q ∅ S := by
    intro y hy
    have reg := root y hy
    exact Or.inl ⟨reg.1,reg.isolated.mono fun _ h eq => h eq.2⟩
  have cover : S ⊆ (S ∩ {y | Live F y}) ∪ (S \ {y | Live F y}) := by
    intro y hy
    by_cases ok : Live F y
    · exact Or.inl ⟨hy,ok⟩
    exact Or.inr ⟨hy,ok⟩
  have paid : (S ∩ {y | Live F y}).encard ≤ HeightApolloniusPattern.budget n b d :=
    live (fun _ hy => hy.2) (fun y hy => law y hy.1) (fun y hy => root y hy.1)
  rw [bound,Nat.cast_add]
  exact (encard_mono cover).trans ((encard_union_le ..).trans
    (add_le_add paid (missing pop red law)))

theorem finite {T : Finset Space} (red : Primitive F) (law : ∀ y ∈ T, Law F p y)
    (root : ∀ y ∈ T, Nondegenerate p q y) : T.card ≤ bound n b d := by
  have cap := regular (S := T) red law root
  rw [encard_coe_eq_coe_finsetCard] at cap
  exact_mod_cast cap

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCompression
