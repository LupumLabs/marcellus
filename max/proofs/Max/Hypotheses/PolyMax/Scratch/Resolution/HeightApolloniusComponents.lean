import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBarrier
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusEquilibrium

/-! # From real graphs to arbitrary spatial samples

At each observation the two equations are required to vanish and
their gradients to be independent. The usable projection minor can vary.
No connectedness, compactness or a priori finiteness of the selected
positions is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusComponents

open HeightApolloniusJet HeightApolloniusCross HeightApolloniusSheet
open HeightApolloniusObservation HeightApolloniusBarrier HeightApolloniusCount
open MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {P Q : Poly} {S : Set Space} {n d b : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def meets (P Q : Poly) (y : Space) :=
  eval (point.symm y) P = 0 ∧ eval (point.symm y) Q = 0 ∧ Transverse P Q (point.symm y)

def graphs (d n : ℕ) := 3 * charge d (2*n)

theorem finite_bound (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (meet : ∀ y ∈ S, meets P Q y) (off : ∀ y ∈ S, ∀ i, y ≠ p i)
    (cap : ∀ k I f, Chart P Q k I f → (∀ t ∈ I, eval (f t) (guard p) ≠ 0) →
      ∀ U : Finset ℝ, (∀ t ∈ U, t ∈ I ∧ point (f t) ∈ S) → U.card ≤ b)
    (T : Finset Space) (sub : (T : Set Space) ⊆ S) :
    T.card ≤ graphs d n * b := by
  classical
  let B := T.image point.symm
  have rep {z : Point} (h : z ∈ B) : point z ∈ S := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    rw [point.apply_symm_apply]
    exact sub hy
  let A := fun k => B.filter (fun z => z ∈ locus P Q (guard p) k)
  have localCap (k : Fin 3) : (A k).card ≤ b * charge d (2*n) := by
    apply count hp hq (guard_degree p) (A k) (k := k) (fun _ h => (Finset.mem_filter.mp h).2)
    intro I f G live U hit
    exact cap k I f G live U fun t ht =>
      ⟨(hit _ ht).1,rep (Finset.mem_filter.mp (hit _ ht).2).1⟩
  have cover : B ⊆ Finset.univ.biUnion A := by
    intro z h
    have hx := meet _ (rep h)
    rw [meets,point.symm_apply_apply] at hx
    obtain ⟨a,c,k,hk⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨h,a,c,hk,(valid p z).mpr (off _ (rep h))⟩⟩
  have size : B.card = T.card := Finset.card_image_of_injective _ point.symm.injective
  rw [← size]
  refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (fun k _ => localCap k)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,graphs]
  exact le_of_eq (by ring)

theorem transfer (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (meet : ∀ y ∈ S, meets P Q y) (off : ∀ y ∈ S, ∀ i, y ≠ p i)
    (cap : ∀ k I f, Chart P Q k I f → (∀ t ∈ I, eval (f t) (guard p) ≠ 0) →
      ∀ U : Finset ℝ, (∀ t ∈ U, t ∈ I ∧ point (f t) ∈ S) → U.card ≤ b) :
    S.encard ≤ (↑(graphs d n * b) : ℕ∞) := by
  by_contra! high
  have step : ((graphs d n * b + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (ENat.coe_ne_top _)).mpr high
  obtain ⟨T,sub,size⟩ := exists_subset_encard_eq step
  have fin := finite_of_encard_eq_coe size
  have le := finite_bound hp hq meet off cap fin.toFinset (by simpa using sub)
  rw [fin.encard_eq_coe_toFinset_card,Nat.cast_inj] at size
  omega

theorem isolated (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (meet : ∀ y ∈ S, meets P Q y) (iso : S ⊆ isolatedLocus p q) :
    S.encard ≤ (↑(graphs d n * price (d+2) n) : ℕ∞) := by
  apply transfer hp hq meet (p := p) (fun _ h => (iso h).1.1)
  intro _ _ _ G live T hit
  exact HeightApolloniusEquilibrium.within_sheet G hp hq live T fun t h =>
    ⟨(hit t h).1,iso (hit t h).2⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusComponents
