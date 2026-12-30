import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusDescent
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusComponents

/-! # A polynomial menu of pairs covering every position

Take a derivative chain for one equation omitting each of the three
coordinates. At an arbitrary observation the first chain supplies a
nonzero partial in coordinate 1 or 2. The chain omitting that coordinate
supplies a second independent gradient. At most 2D² pairs suffice at
degree D, including multiple components and singular points of the
original equations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAtlas

open HeightApolloniusJet HeightApolloniusObservation HeightApolloniusComponents
open HeightApolloniusOmit HeightApolloniusDescent MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {S : Set Space} {N D B : ℕ}

def sample (S : Set Space) (y : S) : Point := point.symm y.val

def cost (D : ℕ) := 2*D^2

def LocalBound (S : Set Space) (D B : ℕ) :=
  ∀ (U : Set Space), U ⊆ S → ∀ P Q : Poly, P.totalDegree ≤ D → Q.totalDegree ≤ D →
    (∀ x ∈ U, meets P Q x) → U.encard ≤ B

theorem atlas (h : Thin (sample S) N) :
    ∃ F : Finset (Poly × Poly), F.card ≤ cost (N+1) ∧
      (∀ a ∈ F, a.1.totalDegree ≤ N+1 ∧ a.2.totalDegree ≤ N+1) ∧
      ∀ x ∈ S, ∃ a ∈ F, meets a.1 a.2 x := by
  classical
  choose T size good hit using table h
  let V := T 1 ∪ T 2
  have cap : V.card ≤ N+1+(N+1) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add (size 1) (size 2))
  refine ⟨(T 0) ×ˢ V,?_,?_,?_⟩
  · rw [Finset.card_product]
    exact (Nat.mul_le_mul (size 0) cap).trans (le_of_eq (by unfold cost; ring))
  · intro a ha
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ha
    refine ⟨(good 0 _ hp).1,?_⟩
    exact (Finset.mem_union.mp hq).elim (fun h => (good 1 _ h).1) (fun h => (good 2 _ h).1)
  intro x hx
  let y : S := ⟨x,hx⟩
  obtain ⟨P,hp,zero,j,nz⟩ := hit 0 y
  obtain ⟨Q,hq,other,l,nonzero⟩ := hit j y
  have nj : j ≠ 0 := by
    intro eq
    rw [eq,(good 0 _ hp).2,map_zero] at nz
    exact nz rfl
  have sub : Q ∈ V := by
    apply Finset.mem_union.mpr
    fin_cases j
    · exact False.elim (nj rfl)
    · exact Or.inl hq
    exact Or.inr hq
  exact ⟨(P,Q),Finset.mem_product.mpr ⟨hp,sub⟩,zero,other,
    independent nz (good j _ hq).2 nonzero⟩

theorem combine {α : Type*} (F : Finset α) (A : α → Set Space)
    (cover : ∀ y ∈ S, ∃ a ∈ F, y ∈ A a)
    (pay : ∀ a ∈ F, (S ∩ A a).encard ≤ B) :
    S.encard ≤ (↑(F.card*B) : ℕ∞) := by
  classical
  by_contra! high
  have step : ((F.card*B + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr high
  obtain ⟨T,sub,size⟩ := exists_subset_encard_eq step
  have fin := finite_of_encard_eq_coe size
  let L := fun a => fin.toFinset.filter fun z => z ∈ A a
  have incl : fin.toFinset ⊆ F.biUnion L := by
    intro x hx
    obtain ⟨a,ha,mem⟩ := cover x (sub (fin.mem_toFinset.mp hx))
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hx,mem⟩⟩
  have cap (a) (ha : a ∈ F) : (L a).card ≤ B := by
    have le : (↑(L a) : Set Space) ⊆ S ∩ A a := by
      intro x hx
      obtain ⟨hx,mem⟩ := Finset.mem_filter.mp hx
      exact ⟨sub (fin.mem_toFinset.mp hx),mem⟩
    simpa only [encard_coe_eq_coe_finsetCard,Nat.cast_le] using
      (encard_mono le).trans (pay a ha)
  have small := (Finset.card_le_card incl).trans (Finset.card_biUnion_le_card_mul F L B cap)
  rw [fin.encard_eq_coe_toFinset_card,Nat.cast_inj] at size
  omega

theorem transfer (thin : Thin (sample S) N) (cap : LocalBound S (N+1) B) :
    S.encard ≤ (↑(cost (N+1)*B) : ℕ∞) := by
  obtain ⟨F,size,good,hit⟩ := atlas thin
  refine (combine F (fun a => {x | meets a.1 a.2 x}) hit ?_).trans
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ size))
  exact fun a h => cap _ inter_subset_left _ _ (good _ h).1 (good _ h).2 (fun _ hx => hx.2)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAtlas
