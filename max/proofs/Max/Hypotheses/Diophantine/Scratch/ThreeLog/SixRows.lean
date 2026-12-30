import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixGroup
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Minor

/-! # Trivariate interpolation rows and their square minor

Rows have total additive degree strictly less than K, with multiplicative
exponent strictly less than L. The columns can contain arbitrary repetitions.
Only the existence of the required projected samples matters.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRows

open MvPolynomial SixDegree SixGroup

set_option autoImplicit false
noncomputable section

def Power (K : ℕ) := {e : Fin 3 →₀ ℕ // e 0 + e 1 + e 2 < K}

abbrev Row (K L : ℕ) := Fin L × Power K

variable {K L : ℕ} {A B C₀ : Finset Point} {w : Fin L → Point} {z : Fin L → ℚ}
variable {J : Type*} {x : J → Point} {y : J → ℚ}

instance (K : ℕ) : DecidableEq (Power K) := Classical.typeDecidableEq _

instance (K : ℕ) : Fintype (Power K) := by
  letI : Finite (indices K) :=
    Module.Finite.finite_basis (R := ℚ) (M := Low K) (basisRestrictSupport ℚ (indices K))
  let f (e : Power K) : indices K := ⟨e.1, SixDegree.mem.mpr e.2.le⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun a : indices K => a.val) h)
  letI := Finite.of_injective f inj
  exact Fintype.ofFinite (Power K)

theorem count (K L : ℕ) : 6 * Fintype.card (Row K L) = L * K * (K + 1) * (K + 2) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  cases K with
  | zero =>
    haveI : IsEmpty (Power 0) := ⟨fun e => Nat.not_lt_zero _ e.2⟩
    simp
  | succ n =>
    let e : Power (n + 1) ≃ indices n :=
      ⟨fun m => ⟨m.1, SixDegree.mem.mpr (Nat.le_of_lt_succ m.2)⟩,
        fun m => ⟨m.1, Nat.lt_succ_of_le (SixDegree.mem.mp m.2)⟩, fun _ => rfl, fun _ => rfl⟩
    have d := dimension n
    rw [SixDegree.card, ← Nat.card_congr e, Nat.card_eq_fintype_card] at d
    linarith only [congrArg (L * ·) d]

def polynomial (a : Row K L → ℚ) (l : Fin L) : Poly :=
  ∑ i : Power K, monomial i.1 (a (l, i))

theorem small (hK : 0 < K) (a : Row K L → ℚ) (l : Fin L) :
    (polynomial a l).totalDegree < K := by
  refine Nat.lt_of_le_of_lt ((totalDegree_finsetSum _ _).trans
    (Finset.sup_le (a := K - 1) fun i _ => ?_)) (by omega)
  refine (totalDegree_monomial_le _ _).trans ?_
  change (i.1.sum fun _ n => n) ≤ K - 1
  rw [SixDegree.degree]
  exact Nat.le_pred_of_lt i.2

theorem recover (a : Row K L → ℚ) (l : Fin L) (i : Power K) :
    coeff i.1 (polynomial a l) = a (l, i) := by
  simp only [polynomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  intro j _ ne
  simp [show j.1 ≠ i.1 from fun h => ne (Subtype.ext h)]

def entry (r : Row K L) (x : Point) (y : ℚ) : ℚ :=
  x 0 ^ r.2.1 0 * x 1 ^ r.2.1 1 * x 2 ^ r.2.1 2 * y ^ r.1.val

theorem expand (a : Row K L → ℚ) (x : Point) (y : ℚ) :
    value (polynomial a) Fin.val x y = ∑ r, a r * entry r x y := by
  rw [value, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [polynomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [entry, mul_assoc]

def Covers (x : J → Point) (y : J → ℚ) (w : Fin L → Point) (z : Fin L → ℚ)
    (A B C₀ : Finset Point) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C₀, ∃ t ≠ 0, ∀ i, ∃ j, x j = c + b + a + w i ∧ y j = z i * t

def table (K L : ℕ) (x : J → Point) (y : J → ℚ) : Matrix (Row K L) J ℚ :=
  Matrix.of fun r j => entry r (x j) (y j)

theorem independent (inj : Function.Injective z) (pos : ∀ i, 0 < z i)
    (size : Large (L * (K - 1)) A B C₀) (hw : Covers x y w z A B C₀) :
    LinearIndependent ℚ (table K L x y).row := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro v hv r
  have hz : polynomial v = 0 := by
    refine dense (w := w) inj pos size (small (Nat.zero_lt_of_lt r.2.2) v) ?_
    intro a ha b hb c hc
    obtain ⟨t, ht, h⟩ := hw a ha b hb c hc
    refine ⟨t, ht, fun i => ?_⟩
    obtain ⟨j, hj, hj'⟩ := h i
    rw [← hj, ← hj', expand]
    have g := congrFun hv j
    rw [Finset.sum_apply] at g
    exact g
  rw [← recover v r.1 r.2, hz, Pi.zero_apply, coeff_zero]

theorem minor [Fintype J] (inj : Function.Injective z) (pos : ∀ i, 0 < z i)
    (size : Large (L * (K - 1)) A B C₀) (hw : Covers x y w z A B C₀) :
    ∃ e : Row K L ↪ J, (Matrix.of fun r i => entry r (x (e i)) (y (e i))).det ≠ 0 :=
  Minor.select (table K L x y) (independent inj pos size hw)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRows
