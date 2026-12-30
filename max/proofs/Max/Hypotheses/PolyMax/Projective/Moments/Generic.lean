import Max.Hypotheses.PolyMax.Projective.Distinct
import Max.Hypotheses.PolyMax.Projective.Moments
import Mathlib.Data.Nat.Choose.Basic

/-! # Sharp sign-change bound for generic full moment data -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial MeasureTheory
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ}

def solutions (t c : Fin (n+1) → ℝ) (α : ℝ) (a : ℕ) : Set ℝ[X] :=
  {Q | Q.Monic ∧ Q.natDegree = 2*a ∧ (∀ x, 0 < Q.eval x) ∧ Vanish t c α Q a}

def offsets (t : Fin (n+1) → ℝ) (j : Fin (n+1)) := t j - t 0

theorem offsets_strict (ht : StrictMono t) : StrictMono (offsets t) :=
  fun _ _ lt => sub_lt_sub_right (ht lt) _

@[simp] theorem offsets_zero (t : Fin (n+1) → ℝ) : offsets t 0 = 0 := sub_self _

theorem weights_perm {b m : ℕ} (d c : Fin m → ℝ) (r : ℝ)
    (y : Fin b → ℂ) (e : Equiv.Perm (Fin b)) :
    weights d c (fun _ => r) (y ∘ e) = weights d c (fun _ => r) y := by
  funext j
  exact congrArg (c j * ·) (Equiv.prod_comp e (fun i => factor (d j) r (y i)))

theorem system_perm {b m : ℕ} (d c : Fin m → ℝ) (r : ℝ)
    (y : Fin b → ℂ) (e : Equiv.Perm (Fin b)) :
    system d c (fun _ => r) (y ∘ e) = system d c (fun _ => r) y ∘ e := by
  funext i
  rw [system,weights_perm]
  rfl

private theorem samples (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α)
    (good : RegularMerges (offsets t) c (fun _ : Fin a => 2*(α-1)))
    (A : Finset ℝ[X]) (ok : ∀ Q ∈ A, Q ∈ solutions t c α a) :
    A.card ≤ (budget c).choose a := by
  let r : Fin a → ℝ := fun _ => 2*(α-1)
  obtain ⟨S,h⟩ := good.fiber
  have rep (Q) (hQ : Q ∈ A) : ∃ y : Fin a → ℂ, Upper y ∧ Function.Injective y ∧
      system (offsets t) c r y = 0 ∧ Q.map Complex.ofRealHom = reconstruct (t 0) y := by
    obtain ⟨monic,size,pos,mom⟩ := ok Q hQ
    obtain ⟨y,upper,hn,eq,hq,_,mult⟩ := slots monic size pos mom
    refine ⟨y,upper,?_,eq,hq⟩
    intro i j same
    exact by_contra fun hne => h.simple y ((h.mem _).mpr ⟨hn,eq⟩) i (mult i j hne same)
  choose! y hy using rep
  let P := Equiv.Perm (Fin a)
  let f := fun p : P × ℝ[X] => y p.2 ∘ p.1
  let D := (univ : Finset P) ×ˢ A
  have inj : InjOn f (↑D : Set (P × ℝ[X])) := by
    rintro ⟨e,Q⟩ hQ ⟨g,R⟩ hR eq
    have h1 := hy Q (mem_product.mp hQ).2
    have h2 := hy R (mem_product.mp hR).2
    have same : Q = R := by
      apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
      rw [h1.2.2.2,h2.2.2.2,← reconstruct_perm (t 0) (y Q) e,
        ← reconstruct_perm (t 0) (y R) g]
      exact congrArg (reconstruct (t 0)) eq
    subst R
    exact Prod.ext (Equiv.ext fun i => h1.2.1 (congrFun eq i)) rfl
  have hit (v) (mem : v ∈ D.image f) :
      Upper v ∧ Function.Injective v ∧ system (offsets t) c r v = 0 := by
    obtain ⟨⟨e,Q⟩,hQ,rfl⟩ := mem_image.mp mem
    obtain ⟨up,ii,eq,_⟩ := hy Q (mem_product.mp hQ).2
    exact ⟨fun i => up (e i),ii.comp e.injective, by
      change system (offsets t) c r (y Q ∘ e) = 0
      rw [system_perm,eq]; rfl⟩
  have bound := upper_count (offsets_strict ht) (offsets_zero t) nz
    (show ∀ i, 0 ≤ r i from fun _ => mul_nonneg (by norm_num) (sub_nonneg.mpr ha))
    good _ hit
  rw [card_image_of_injOn inj,Nat.descFactorial_eq_factorial_mul_choose] at bound
  simp only [D,P,card_product,card_univ,Fintype.card_perm,Fintype.card_fin] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.factorial_pos a)

theorem encard_of_samples {E : Type*} {s : Set E} {k : ℕ}
    (h : ∀ A : Finset E, (∀ x ∈ A, x ∈ s) → A.card ≤ k) : s.encard ≤ k := by
  by_contra! lt
  have next : ((k + 1 : ℕ) : ℕ∞) ≤ s.encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (by simp)).mpr lt
  obtain ⟨S,sub,eq⟩ := exists_subset_encard_eq next
  have fin := finite_of_encard_eq_coe eq
  rw [fin.encard_eq_coe_toFinset_card, Nat.cast_inj] at eq
  have le := h fin.toFinset fun _ hx => sub (fin.mem_toFinset.mp hx)
  omega

theorem bound_of_regular (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α)
    (good : RegularMerges (offsets t) c (fun _ : Fin a => 2*(α-1))) :
    (solutions t c α a).encard ≤ (budget c).choose a :=
  encard_of_samples (samples ht nz ha good)

/-- The exceptional set may depend on the nodes, degree and exponent. -/
theorem ae_bound (ht : StrictMono t) (ha : 1 ≤ α) (a : ℕ) :
    ∀ᵐ c : Fin (n+1) → ℝ, (solutions t c α a).encard ≤ (budget c).choose a := by
  have hd := (offsets_strict ht).injective
  have pos : ∀ _ : Fin a, 0 ≤ 2*(α-1) := fun _ => by linarith
  filter_upwards [ae_regularMerges hd (offsets_zero t) (r := fun _ : Fin a => 2*(α-1)) pos,
    ae_regular hd (fun _ : Fin a => 2*(α-1))] with c all nz
  exact bound_of_regular ht nz.1 ha all

end
end Max.Hypotheses.PolyMax.Projective.Moments
