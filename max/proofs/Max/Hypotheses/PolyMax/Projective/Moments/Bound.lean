import Max.Hypotheses.PolyMax.Projective.Allocation
import Max.Hypotheses.PolyMax.Projective.Perturb
import Max.Hypotheses.PolyMax.Projective.Moments.Generic

/-! # The sharp binomial bound for full inverse-power moments -/

namespace Max.Hypotheses.PolyMax.Projective.Moments

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Polynomial Finset
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ} {Q : ℝ[X]} {y : Fin a → ℂ}

/-- One binomial factor per distinct upper slot, allowing repeated roots. -/
def cost (t c : Fin (n+1) → ℝ) (α : ℝ) (y : Fin a → ℂ) :=
  multiplicity y (rowOrder (offsets t) (weights (offsets t) c (fun _ => 2*(α-1)) y))

theorem cost_pos (ht : StrictMono t) (nc : ∃ j, c j ≠ 0)
    (sol : Q ∈ solutions t c α a) (up : Upper y)
    (hq : Q.map Complex.ofRealHom = reconstruct (t 0) y) : 0 < cost t c α y := by
  obtain ⟨_,size,pos,mom⟩ := sol
  have eq := mom.ordered size pos hq up
  have hn := up.noPole (offsets t)
  have nw := weights_nonzero nc (fun _ => 2*(α-1)) hn
  unfold cost multiplicity
  apply Finset.prod_pos
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  have ord := order_spec (offsets_strict ht).injective nw (hn i) (congrFun eq i)
  exact Nat.choose_pos (mom.multiplicity_le size pos hq up (up i) ord.2.2)

theorem weighted (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α)
    (A : Finset ℝ[X]) (z : ℝ[X] → Fin a → ℂ)
    (rep : ∀ Q ∈ A, Upper (z Q) ∧
      system (offsets t) c (fun _ => 2*(α-1)) (z Q) = 0 ∧
      Q.map Complex.ofRealHom = reconstruct (t 0) (z Q)) :
    ∑ Q ∈ A, cost t c α (z Q) ≤ (budget c).choose a := by
  let r : Fin a → ℝ := fun _ => 2*(α-1)
  let f := fun Q => arrangements (z Q)
  have dis : (↑A : Set ℝ[X]).PairwiseDisjoint f := by
    intro Q hQ R hR ne
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨e,_,he⟩ := mem_image.mp hv
    obtain ⟨g,_,hg⟩ := mem_image.mp hv'
    apply ne
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [(rep Q hQ).2.2,(rep R hR).2.2,← reconstruct_perm (t 0) (z Q) e,
      ← reconstruct_perm (t 0) (z R) g]
    exact congrArg (reconstruct (t 0)) (he.trans hg.symm)
  have ok (v) (hv : v ∈ A.biUnion f) : Upper v ∧ system (offsets t) c r v = 0 := by
    obtain ⟨Q,hQ,hv⟩ := mem_biUnion.mp hv
    obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    obtain ⟨up,eq,_⟩ := rep Q hQ
    refine ⟨fun i => up (e i),?_⟩
    rw [system_perm,eq]; rfl
  have count := weighted_upper (offsets_strict ht) (offsets_zero t) nz
    (show ∀ i, 0 ≤ r i from fun _ => mul_nonneg (by norm_num) (sub_nonneg.mpr ha)) _ ok
  rw [sum_biUnion dis,Nat.descFactorial_eq_factorial_mul_choose] at count
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos a)
  rw [mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun Q _ => ?_)) count
  unfold cost
  rw [allocation_eq]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨e,_,rfl⟩ := mem_image.mp hv
  unfold weightCount
  rw [weights_perm]

/-- The bound includes singular polynomials and exceptional nonzero coefficients. -/
theorem bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ) :
    (solutions t c α a).encard ≤ (budget c).choose a := by
  apply encard_of_samples
  intro A ok
  have rep (Q) (hQ : Q ∈ A) : ∃ y : Fin a → ℂ, Upper y ∧
      system (offsets t) c (fun _ => 2*(α-1)) y = 0 ∧
      Q.map Complex.ofRealHom = reconstruct (t 0) y := by
    obtain ⟨monic,size,pos,mom⟩ := ok Q hQ
    obtain ⟨y,up,_,eq,hq,_⟩ := slots monic size pos mom
    exact ⟨y,up,eq,hq⟩
  choose! z hz using rep
  refine le_trans ?_ (weighted ht nz ha A z hz)
  rw [← show ∑ _Q ∈ A, (1 : ℕ) = A.card by simp]
  exact sum_le_sum fun Q hQ => cost_pos ht ⟨0,nz 0⟩ (ok Q hQ) (hz Q hQ).1 (hz Q hQ).2.2

end
end Max.Hypotheses.PolyMax.Projective.Moments
