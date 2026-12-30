import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Minor

/-! # One additive variable and one positive multiplicative variable

A zero estimate for an asymmetric two-set sum. Embed the additive line as
the first coordinate in the plane. The second coordinate is free, so each
elimination root gives a whole vertical line. The elementary univariate
root bound now applies directly to the existing coefficient determinant.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneZero

open MvPolynomial Filtration Triangle Interpolate Leading PositiveGroup

set_option autoImplicit false
noncomputable section

abbrev Node := ℚ × ℚ

abbrev Row (K L : ℕ) := Fin L × Fin K

def join (a b : Node) : Node := (a.1 + b.1, a.2 * b.2)

def lift (a : Node) (t : ℚ) : Site := ((a.1, t), a.2)

variable {K L : ℕ} {I J : Type*} [Fintype I]

theorem lines {f : Plane} {x : I → ℚ} (inj : Function.Injective x)
    (card : f.totalDegree < Fintype.card I) (h : ∀ i t, atPoint (x i, t) f = 0) :
    f = 0 := by
  apply (finSuccEquiv ℚ 1).injective
  rw [map_zero]
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    ((C_injective (Fin 1) ℚ).comp inj)
  · intro i
    apply MvPolynomial.funext
    intro t
    rw [Function.comp_apply, eval_polynomial_eval_finSuccEquiv, eval_C, map_zero]
    have eq : (fun j : Fin 2 => Fin.cases (x i) t j) = ![x i, t 0] := by
      ext j
      fin_cases j <;> rfl
    rw [eq]
    exact h i (t 0)
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree f _).trans_lt card

/-- Separate the hypotheses on the elimination nodes and on the test points. -/
structure Samples (K L : ℕ) (a : Fin L → Node) (b : I → Node) : Prop where
  pos : ∀ i, 0 < (a i).2
  distinct : Function.Injective (fun i => (a i).2)
  nonzero : ∀ j, (b j).2 ≠ 0
  injective : Function.Injective (fun j => (b j).1)
  card : L * (K - 1) < Fintype.card I

variable {a : Fin L → Node} {b : I → Node}

theorem zero (hs : Samples K L a b) {Q : Fin L → Plane}
    (hQ : ∀ l, (Q l).totalDegree < K)
    (h : ∀ i j t, value Q Fin.val (combine (lift (a i) 0) (lift (b j) t)) = 0) :
    Q = 0 := by
  classical
  funext l
  by_contra bad
  let A := Finset.univ.filter fun i => Q i ≠ 0
  have ha : 0 < A.card := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩⟩
  let e := A.equivFin.symm
  let f (i : Fin A.card) := (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have nz (i) : (Q ∘ f) i ≠ 0 := (Finset.mem_filter.mp (e i).property).2
  let w (i : Fin A.card) := lift (a (f i)) 0
  have hi : Function.Injective (fun i => (w i).2) := hs.distinct.comp hf
  obtain ⟨ne, deg⟩ := det_degree nz (Fin.val_injective.comp hf)
    (fun i => (w i).1) hi (fun i => hs.pos _)
  apply ne
  apply lines hs.injective
  · rw [deg]
    have le : A.card ≤ L := by simpa using Finset.card_le_univ A
    exact (degree_bound (Q := Q ∘ f) (fun i => hQ _) le).trans_lt hs.card
  intro j t
  refine eliminates ha w (lift (b j) t) (hs.nonzero j) (fun i => ?_)
  let z := combine (w i) (lift (b j) t)
  let term (l : Fin L) := atPoint z.1 (Q l) * z.2 ^ l.val
  calc
    value (Q ∘ f) (Fin.val ∘ f) z = ∑ l : A, term l := e.sum_comp (fun l => term l)
    _ = ∑ l ∈ A, term l := Finset.sum_coe_sort A term
    _ = ∑ l, term l := Finset.sum_filter_of_ne fun l _ hn hz => hn (by simp [term, hz])
    _ = 0 := h (f i) j t

def exponent (i : Fin K) : Fin 2 →₀ ℕ := pair i.val 0

theorem exponent_inj : Function.Injective (exponent (K := K)) := by
  intro i j h
  apply Fin.ext
  simpa only [exponent, pair_fst] using
    congrArg (fun m : Fin 2 →₀ ℕ => m 0) h

def polynomial (c : Row K L → ℚ) (l : Fin L) : Plane :=
  ∑ i : Fin K, monomial (exponent i) (c (l, i))

theorem recover (c : Row K L → ℚ) (l : Fin L) (i : Fin K) :
    coeff (exponent i) (polynomial c l) = c (l, i) := by
  simp [polynomial, coeff_sum, coeff_monomial, exponent_inj.eq_iff]

theorem small (hk : 0 < K) (c : Row K L → ℚ) (l : Fin L) :
    (polynomial c l).totalDegree < K := by
  refine Nat.lt_of_le_of_lt ((totalDegree_finsetSum _ _).trans
    (Finset.sup_le (a := K - 1) fun i _ => ?_)) (by omega)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((exponent i).sum fun _ m => m) ≤ K - 1
  rw [degree_pair, exponent, pair_fst, pair_snd, add_zero]
  exact Nat.le_pred_of_lt i.isLt

def entry (r : Row K L) (x : Node) : ℚ := x.1 ^ r.2.val * x.2 ^ r.1.val

theorem expand (c : Row K L → ℚ) (x y : Node) (t : ℚ) :
    value (polynomial c) Fin.val (combine (lift x 0) (lift y t)) =
      ∑ r, c r * entry r (join x y) := by
  rw [value, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [polynomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atPoint, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [exponent, pair_fst, pair_snd, entry, lift, combine, join, mul_assoc]

def table (K L : ℕ) (z : J → Node) : Matrix (Row K L) J ℚ :=
  Matrix.of fun r j => entry r (z j)

variable {z : J → Node}

theorem independent (hs : Samples K L a b) (cover : ∀ i j, ∃ k, z k = join (a i) (b j)) :
    LinearIndependent ℚ (table K L z).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc r
  have hv : polynomial c = 0 := by
    refine zero hs (small (Nat.zero_lt_of_lt r.2.isLt) c) ?_
    intro i j t
    obtain ⟨k, hk⟩ := cover i j
    rw [expand, ← hk]
    have e := congrFun hc k
    rw [Finset.sum_apply] at e
    exact e
  rw [← recover c r.1 r.2, hv, Pi.zero_apply, coeff_zero]

/-- A square minor with all rows and distinct column indices. -/
theorem minor [Fintype J] (hs : Samples K L a b) (cover : ∀ i j, ∃ k, z k = join (a i) (b j)) :
    ∃ e : Row K L ↪ J, (Matrix.of fun r j => entry r (z (e j))).det ≠ 0 :=
  Minor.select _ (independent hs cover)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneZero
