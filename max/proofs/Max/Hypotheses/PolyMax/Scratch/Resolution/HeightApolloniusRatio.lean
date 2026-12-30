import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAmbient
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCore

/-! # Low-degree distance products on finite or infinite samples

A law allows either sign of the rational representative independently
at each point. The resulting spatial equation is nonzero for every
nonempty support of distinct sites. The law need not extend off the
sample at this stage.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRatio

open HeightApolloniusJet HeightApolloniusObservation HeightApolloniusSquare
open HeightApolloniusRestriction HeightApolloniusCoprime MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {n r : ℕ} {S : Set Space} {p : Fin n → Space} {s : Finset (Fin n)}
  {P Q : Poly}

def cleared (p : Fin n → Space) (s : Finset (Fin n)) (P Q : Poly) :=
  P^2 - Q^2 * ∏ i ∈ s, radial (p i)

structure Law (S : Set Space) (p : Fin n → Space) (s : Finset (Fin n))
    (P Q : Poly) (r : ℕ) : Prop where
  num : P.totalDegree ≤ r
  den : Q.totalDegree ≤ r
  live : ∀ x ∈ S, read x Q ≠ 0
  holds : ∀ x ∈ S, (read x P)^2 = (read x Q)^2 * product p s x

def cost (r n : ℕ) := 2*(r+n)

theorem relation (p : Fin n → Space) (s : Finset (Fin n)) (P Q : Poly) (x : Space) :
    read x (cleared p s P Q) = 0 ↔ (read x P)^2 = (read x Q)^2 * product p s x := by
  simp only [cleared,map_sub,map_mul,map_pow,map_prod,radial_eval,product,sub_eq_zero]

theorem low (p : Fin n → Space) (s : Finset (Fin n)) (a : P.totalDegree ≤ r)
    (b : Q.totalDegree ≤ r) :
    (cleared p s P Q).totalDegree ≤ cost r s.card := by
  have cap : (∏ i ∈ s, radial (p i)).totalDegree ≤ 2*s.card := by
    apply (totalDegree_finsetProd ..).trans
    simpa [radii,mul_comm] using Finset.sum_le_sum (s := s) fun i _ => radii_degree p i
  have f := (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 a)
  have g := (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 b)
  have h := (totalDegree_mul ..).trans (Nat.add_le_add g cap)
  exact (totalDegree_sub ..).trans (max_le (f.trans (by unfold cost; omega))
    (h.trans (by unfold cost; omega)))

theorem degree (h : Law S p s P Q r) : (cleared p s P Q).totalDegree ≤ cost r n := by
  have cards : s.card ≤ n := by simpa using Finset.card_le_univ s
  exact (low p s h.num h.den).trans (by unfold cost; omega)

theorem nonzero (inj : Set.InjOn p s) (hs : s.Nonempty) (ne : S.Nonempty)
    (h : Law S p s P Q r) : cleared p s P Q ≠ 0 := by
  intro eq
  obtain ⟨x,hx⟩ := ne
  apply HeightApolloniusAmbient.ambient inj hs
  refine ⟨x,(HeightApolloniusForm.zero_iff 0).mpr rfl x,P,Q,h.live x hx,?_⟩
  exact fun y _ => (relation p s P Q y).mp (by rw [eq,map_zero])

theorem equation (inj : Set.InjOn p s) (hs : s.Nonempty) (ne : S.Nonempty)
    (h : Law S p s P Q r) : Equation S (cost r n) (cleared p s P Q) :=
  ⟨nonzero inj hs ne h,degree h,fun x hx => (relation p s P Q x).mpr (h.holds x hx)⟩

theorem signed (p : Fin n → Space) (s : Finset (Fin n)) (P Q : Poly)
    (num : P.totalDegree ≤ r) (den : Q.totalDegree ≤ r)
    (live : ∀ x ∈ S, read x Q ≠ 0) (a : Space → ℝ) (unit : ∀ x ∈ S, a x ^ 2 = 1)
    (fit : ∀ x ∈ S, read x P = read x Q * a x * ∏ i ∈ s, dist x (p i)) :
    Law S p s P Q r := by
  refine ⟨num,den,live,?_⟩
  intro x hx
  rw [fit _ hx,mul_pow,mul_pow,unit _ hx,mul_one,product,Finset.prod_pow]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRatio
