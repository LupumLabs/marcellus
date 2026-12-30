import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightChart
import Max.Hypotheses.PolyMax.Challenge.Height.Polynomial

/-! # The reduced exceptional-set polynomial on all signings

Use the same charge, signed mass and distinct-position factors as
Challenge.Height.Polynomial. Only the incidence discriminant changes.
D and B already allow for multiplication by the boundary factors used
at the grid-sampling step.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightPolynomial

open Height Challenge.Chamber

set_option autoImplicit false
noncomputable section

def D (n : ℕ) :=
  2 * (4*n * HeightLayers.width (4*n) (10*n)) + n*n + 9*n + 1 + 2^n

def B (n : ℕ) := HeightChart.cost n + n*n + 5*n + n*2^n

variable {n : ℕ} {η : Slot n → ℝ}

open MvPolynomial Finset

private def separation (a : Fin n × Fin n) : Poly (Slot n) :=
  if a.1 = a.2 then 1 else X (a.1,some 0) - X (a.2,some 0)

private def support (n : ℕ) : Poly (Slot n) :=
  (∏ a : Fin n × Fin n, separation a) * ∏ i : Fin n, X (i,none)

private theorem support_ne (n : ℕ) : support n ≠ 0 := by
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun a _ => ?_)
    (prod_ne_zero_iff.mpr fun i _ => X_ne_zero _)
  unfold separation
  split
  · exact one_ne_zero
  rename_i ne
  exact sub_ne_zero.mpr (X_injective.ne (fun eq => ne (congrArg Prod.fst eq)))

private theorem support_degree (n : ℕ) : (support n).totalDegree ≤ n*n+n := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · have h (a : Fin n × Fin n) : (separation a).totalDegree ≤ 1 := by
      unfold separation
      split
      · simp
      exact (totalDegree_sub ..).trans (by simp)
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s := univ) (fun a _ => h a)
  exact (totalDegree_finsetProd _ _).trans (by simp)

private theorem support_weight (n : ℕ) : weight (support n) ≤ 2^(n*n) := by
  have h (a : Fin n × Fin n) : weight (separation a) ≤ 2 := by
    unfold separation
    split
    · simp
    exact (weight_sub_le ..).trans (by simp)
  refine (weight_mul_le _ _).trans ((Nat.mul_le_mul (weight_prod_le ..)
    (weight_prod_le ..)).trans ?_)
  simpa using prod_le_prod' (s := univ) (fun a _ => h a)

private theorem support_ok (live : value (support n) η ≠ 0) :
    Function.Injective (positions η) ∧ ∀ i, charges η i ≠ 0 := by
  rw [support,value_mul,mul_ne_zero_iff,value_prod,value_prod,prod_ne_zero_iff,
    prod_ne_zero_iff] at live
  constructor
  · intro i j eq
    by_contra ne
    have same : η (i,some 0) = η (j,some 0) := congrArg (fun x : Space => x 0) eq
    exact live.1 (i,j) (mem_univ _) (by simp [separation,ne,same])
  exact fun i => by simpa [charges] using live.2 i (mem_univ _)

open Electrostatics in
private theorem one_site (p : Fin 1 → Space) (r : Fin 1 → ℝ) (nz : r 0 ≠ 0)
    {x : Space} (hx : Equilibrium p r x) : False := by
  have ne : Electrostatics.weight p r x 0 ≠ 0 :=
    div_ne_zero nz (pow_ne_zero 3 (dist_ne_zero.mpr (hx.1 0)))
  exact smul_ne_zero ne (sub_ne_zero.mpr (hx.1 0)) (by simpa [field] using hx.2)

private theorem regularity (hn : 0 < n) :
    ∃ Q : Poly (Slot n), Q ≠ 0 ∧ Q.totalDegree ≤ 2 * (4*n * HeightLayers.width (4*n) (10*n)) ∧
      weight Q ≤ 2 ^ HeightChart.cost n ∧
      ∀ η, value Q η ≠ 0 → (∀ i, charges η i ≠ 0) →
        ∀ r : Fin n → ℝ, (∀ i, |r i| = |charges η i|) →
          ∀ x, Electrostatics.Equilibrium (positions η) r x →
            Electrostatics.Nondegenerate (positions η) r x := by
  by_cases large : 2 ≤ n
  · obtain ⟨Q,ne,deg,small,bad⟩ := HeightChart.discriminant large
    refine ⟨Q,ne,deg,small,fun η live nz r same x root => ?_⟩
    by_contra fail
    exact live (by simpa using bad (positions η) (charges η) r nz same ⟨x,root,fail⟩)
  have eq : n = 1 := by omega
  subst n
  refine ⟨1,one_ne_zero,by simp,by rw [weight_one]; exact Nat.one_le_pow _ _ (by decide),
    fun η _ nz r same x root => ?_⟩
  exact (one_site _ r (abs_ne_zero.mp (by rw [same]; exact abs_ne_zero.mpr (nz 0))) root).elim

/-- Off this hypersurface, all sites are distinct and every signing
is active, nonneutral and regular. The converse is not needed. -/
theorem polynomial (hn : 0 < n) :
    ∃ P : Poly (Slot n), P ≠ 0 ∧
      P.totalDegree + 2 * Fintype.card (Slot n) ≤ D n ∧
      weight P * 2^Fintype.card (Slot n) ≤ 2^B n ∧
      ∀ η, value P η ≠ 0 → AllGood η := by
  obtain ⟨Q,ne,deg,size,reg⟩ := regularity hn
  refine ⟨Q * support n * masses n,mul_ne_zero (mul_ne_zero ne (support_ne n)) (masses_ne hn),
    ?_,?_,?_⟩
  · have bound := (totalDegree_mul (Q * support n) (masses n)).trans
      (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add deg (support_degree n)))
        (masses_degree n))
    rw [card_slot,D]
    omega
  · have bound := (weight_mul_le (Q * support n) (masses n)).trans
      (Nat.mul_le_mul ((weight_mul_le ..).trans (Nat.mul_le_mul size (support_weight n)))
        (masses_weight n))
    rw [card_slot,B]
    refine (Nat.mul_le_mul_right _ bound).trans ?_
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  intro η live
  rw [value_mul,value_mul,mul_ne_zero_iff,mul_ne_zero_iff] at live
  obtain ⟨inj,active⟩ := support_ok live.1.2
  refine allGood_iff.mpr fun r same =>
    ⟨inj,?_,mass_ne live.2 same,reg η live.1.1 active r same⟩
  intro i
  exact abs_ne_zero.mp ((same i).trans_ne (abs_ne_zero.mpr (active i)))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightPolynomial
