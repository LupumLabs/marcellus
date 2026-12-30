import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixSelect

/-! # Independent powers on assigned prime components

Each index carries a rational point, a prime inside its evaluation ideal,
and an equation vanishing there but outside that prime. The equation is
constant on each prime fibre. A selector first isolates one prime. Each
successive coefficient can then be tested at its assigned points before
cancelling the equation modulo that prime.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBundle

open MvPolynomial SixDegree SixPrime SixSelect

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {f g : Poly} {D n : ℕ}
variable {x : ι → Point} {J : ι → Ideal Poly} {R L : ι → Poly} {S : Ideal Poly → Poly}

structure Family (f g : Poly) (D : ℕ) (x : ι → Point) (J : ι → Ideal Poly)
    (R : ι → Poly) : Prop where
  prime : ∀ i, (J i).IsPrime
  apart : ∀ i j, J i ≤ J j → J i = J j
  contains : ∀ i, equations f g ≤ J i
  atPoint : ∀ i, J i ≤ point (x i)
  distinct : ∀ i j, J i = J j → x i = x j → i = j
  escape : ∀ i, R i ∉ J i
  fixed : ∀ i j, J i = J j → R i = R j
  vanishes : ∀ i, eval (x i) (R i) = 0
  degree : ∀ i, (R i).totalDegree ≤ D

open Classical in
def coeff (J : ι → Ideal Poly) (L : ι → Poly) (j : ι) (c : ι → ℚ) : Poly :=
  ∑ i, if J i = J j then C (c i) * L i else 0

def test (S : Ideal Poly → Poly) (J : ι → Ideal Poly) (L R : ι → Poly)
    (a : Fin n × ι) : Poly := S (J a.2) * L a.2 * R a.2 ^ a.1.val

theorem recover (h : Family f g D x J R)
    (hl : ∀ i, eval (x i) (L i) ≠ 0 ∧ ∀ j, x i ≠ x j → eval (x j) (L i) = 0)
    {j : ι} {c : ι → ℚ} {F : Poly} (m : coeff J L j c + F * R j ∈ J j)
    (i : ι) (hi : J i = J j) : c i = 0 := by
  classical
  rw [← hi] at m
  have e := h.atPoint i m
  change eval (x i) (coeff J L j c + F * R j) = 0 at e
  rw [map_add, map_mul, ← h.fixed i j hi, h.vanishes, mul_zero, add_zero, coeff, map_sum,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · rw [if_pos hi, map_mul, eval_C] at e
    exact (mul_eq_zero.mp e).resolve_right (hl i).1
  intro k _ ne
  by_cases hk : J k = J j
  · have diff : x k ≠ x i := fun e => ne (h.distinct k i (hk.trans hi.symm) e)
    rw [if_pos hk, map_mul, (hl k).2 i diff, mul_zero]
  rw [if_neg hk, map_zero]

theorem isolate (h : Family f g D x J R)
    (hs : ∀ i, S (J i) ∉ J i ∧ ∀ j, J i ≠ J j → S (J i) ∈ J j)
    {c : Fin n × ι → ℚ} (m : (∑ a, C (c a) * test S J L R a) ∈ equations f g) (j : ι) :
    (∑ k : Fin n, coeff J L j (fun i => c (k, i)) * R j ^ k.val) ∈ J j := by
  classical
  let u := ∑ k : Fin n, coeff J L j (fun i => c (k, i)) * R j ^ k.val
  have d : (∑ a, C (c a) * test S J L R a) - S (J j) * u ∈ J j := by
    unfold u coeff
    rw [Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (J j).sum_mem fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (J j).sum_mem fun i _ => ?_
    by_cases same : J i = J j
    · rw [if_pos same, test, same, h.fixed i j same]
      convert! (J j).zero_mem using 1
      ring
    rw [if_neg same, zero_mul, mul_zero, sub_zero]
    exact (J j).mul_mem_left _ ((J j).mul_mem_right _ ((J j).mul_mem_right _
      ((hs i).2 j same)))
  have p : S (J j) * u ∈ J j := by
    simpa only [sub_sub_cancel] using (J j).sub_mem (h.contains j m) d
  exact ((h.prime j).mem_or_mem p).resolve_left (hs j).1

theorem free (h : Family f g D x J R)
    (hs : ∀ i, S (J i) ∉ J i ∧ ∀ j, J i ≠ J j → S (J i) ∈ J j)
    (hl : ∀ i, eval (x i) (L i) ≠ 0 ∧ ∀ j, x i ≠ x j → eval (x j) (L i) = 0)
    (c : Fin n × ι → ℚ) (m : (∑ a, C (c a) * test S J L R a) ∈ equations f g) :
    ∀ a, c a = 0 := by
  classical
  rintro ⟨k, j⟩
  have z (r : Fin n) (F : Poly) (g : coeff J L j (fun i => c (r, i)) + F * R j ∈ J j) :
      coeff J L j (fun i => c (r, i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · rename_i same
      dsimp only
      rw [recover h hl g i same, map_zero, zero_mul]
    rfl
  have e := peel (h.prime j) (h.escape j) _ z (isolate h hs m j) k
  exact recover h hl (j := j) (c := fun i => c (k, i)) (F := 0)
    (by rw [e, zero_mul, add_zero]; exact (J j).zero_mem) j rfl

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBundle
