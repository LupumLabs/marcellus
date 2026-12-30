import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixBundle

/-! # Trivariate point bounds with a componentwise third equation

The selectors have a fixed degree cost independent of the number n of
powers used. Taking n larger than that cost times the product of the first
two degrees gives the exact product bound. The third equation may depend
on the minimal prime and only needs to vanish on its assigned points.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCut

open MvPolynomial SixDegree SixPrime SixSelect SixBundle

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {f g : Poly} {D n : ℕ}
variable {x : ι → Point} {J : ι → Ideal Poly} {R : ι → Poly}

theorem bound (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (h : Family f g D x J R) : Fintype.card ι ≤ f.totalDegree * g.totalDegree * D := by
  obtain ⟨S, hs⟩ := separate h.prime h.apart
  obtain ⟨L, hl⟩ := indicators x
  let T := Finset.univ.sup fun i => (S (J i) * L i).totalDegree
  let n := f.totalDegree * g.totalDegree * (T + f.totalDegree + g.totalDegree + 2) + 1
  have deg (a : Fin n × ι) : (test S J L R a).totalDegree ≤ T + n * D := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.le_sup (s := Finset.univ) (f := fun i => (S (J i) * L i).totalDegree)
        (Finset.mem_univ _)
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul a.1.isLt.le (h.degree a.2))
  have e := SixRank.bound hf hg cop (left f g) (right f g) _ deg (free h hs hl)
  rw [Fintype.card_prod, Fintype.card_fin] at e
  by_contra! bad
  have big := Nat.mul_le_mul_left n bad
  have en : n = f.totalDegree * g.totalDegree * (T + f.totalDegree + g.totalDegree + 2) + 1 := rfl
  linarith only [e, big, en]

/-- At most d e distinct, incomparable primes can lie over the two equations
when each has a rational point and a transverse linear equation there. -/
theorem components (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (pr : ∀ i, (J i).IsPrime) (cover : ∀ i, equations f g ≤ J i)
    (antichain : ∀ i j, J i ≤ J j → i = j) (through : ∀ i, J i ≤ point (x i))
    (escape : ∀ i, ∃ k, X k - C (x i k) ∉ J i) :
    Fintype.card ι ≤ f.totalDegree * g.totalDegree := by
  choose k hk using escape
  let R (i) : Poly := X (k i) - C (x i (k i))
  have h : Family f g 1 x J R := by
    refine ⟨pr, fun i j le => congrArg J (antichain i j le), cover, through,
      fun i j h _ => antichain i j h.le, hk, fun i j h => congrArg R (antichain i j h.le),
      fun i => by simp [R], fun i => ?_⟩
    exact (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
  simpa using bound hf hg cop h

/-- Exact rational point estimate. For each minimal prime over f and g that
meets the sample there must be a low-degree equation on that part of the
sample outside the prime. There is no uniform third polynomial assumption. -/
theorem points {s : Finset Point} (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (zf : ∀ a ∈ s, eval a f = 0) (zg : ∀ a ∈ s, eval a g = 0)
    (extra : ∀ K ∈ (equations f g).minimalPrimes, (∃ a ∈ s, K ≤ point a) →
      ∃ r : Poly, r ∉ K ∧ r.totalDegree ≤ D ∧ ∀ a ∈ s, K ≤ point a → eval a r = 0) :
    s.card ≤ f.totalDegree * g.totalDegree * D := by
  classical
  choose J hJ through using fun i : s => cover (zf i i.2) (zg i i.2)
  have get (K : Ideal Poly) : ∃ r : Poly, ∀ i : s, J i = K →
      r ∉ J i ∧ r.totalDegree ≤ D ∧ eval i.val r = 0 := by
    by_cases hit : ∃ i, J i = K
    · obtain ⟨i, rfl⟩ := hit
      obtain ⟨r, hn, hd, hz⟩ := extra (J i) (hJ i) ⟨i, i.2, through i⟩
      refine ⟨r, fun j eq => ?_⟩
      rw [eq]
      exact ⟨hn, hd, hz j j.2 (eq ▸ through j)⟩
    exact ⟨0, fun i hi => (hit ⟨i, hi⟩).elim⟩
  choose R hR using get
  have h : Family f g D (fun i : s => i.val) J (R ∘ J) := by
    refine ⟨fun i => (hJ i).isPrime, ?_, fun i => (hJ i).le, through,
      fun _ _ _ e => Subtype.ext e, fun i => (hR _ i rfl).1,
      fun _ _ e => congrArg R e, fun i => (hR _ i rfl).2.2, fun i => (hR _ i rfl).2.1⟩
    exact fun i j le => le_antisymm le ((hJ j).2 ⟨(hJ i).isPrime, (hJ i).le⟩ le)
  simpa only [Fintype.card_coe] using bound hf hg cop h

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixCut
