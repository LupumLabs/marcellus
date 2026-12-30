import Max.Hypotheses.PolyMax.Sheet.Orthant.Triangle
import Max.Hypotheses.PolyMax.Sheet.Relative.Count

/-! # Removing the common square root

Work modulo d² = Dₐ. Squaring a pair test once gives an affine
expression in d. Each successive multiplication costs at most one
spatial and four ratio degrees for either coefficient.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orthant

open Relative Finset
open Bidegree (level constant Degree)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {t : ℝ}

abbrev block (j : Fin n) := level Spatial (Ratio j)

theorem sum_mem {ι : Type*} [Fintype ι] {a : Degree} (f : ι → Point j → ℝ)
    (h : ∀ i, f i ∈ block j a) : (fun z => ∑ i, f i z) ∈ block j a := by
  simpa only [← Finset.sum_apply] using ((block j a).sum_mem (t := univ) fun i _ => h i)

theorem mul_mem {a b : Degree} {f g : Point j → ℝ}
    (hf : f ∈ block j a) (hg : g ∈ block j b) {c : Degree} (eq : a+b = c) :
    (fun z => f z * g z) ∈ block j c := by
  rw [← eq]
  exact Bidegree.mul hf hg

theorem total_mem (j : Fin n) : (fun z => total (v j z)) ∈ block j (0,exponent n) :=
  sum_mem (fun i z => v j z i ^ exponent n) fun i => power i

private theorem ratio (i : Fin n) : (fun z => v j z i) ∈ block j (0,1) := by
  simpa using power (j := j) (d := 1) i

private theorem expand_pair (p : Fin n → Space) (t : ℝ) (j i l : Fin n) (k : ℕ) :
    ∃ A B : Point j → ℝ, A ∈ block j (k,4*k) ∧ B ∈ block j (k,4*k) ∧
      ∀ z d, d^2 = D p j t z j →
        test (separation p) d (v j z) i l ^ (2*k) = A z + d*B z := by
  let u (z : Point j) := 2 * v j z l - v j z i
  let w (z : Point j) := separation p i l * v j z i * v j z l
  let S (z : Point j) := D p j t z j * (u z * u z) + w z * w z
  let T (z : Point j) := (-2:ℝ) * (u z * w z)
  have du : u ∈ block j (0,1) :=
    (block j _).sub_mem ((block j _).smul_mem (2 : ℝ) (ratio l)) (ratio i)
  have dw : w ∈ block j (0,2) :=
    mul_mem ((block j (0,1)).smul_mem (separation p i l) (ratio i)) (ratio l) rfl
  have dD : (fun z => D p j t z j) ∈ block j (1,0) := square_row j
  have dS : S ∈ block j (1,4) :=
    (block j _).add_mem
      (Bidegree.mono (a := (1,2)) (by decide) (mul_mem dD (mul_mem du du rfl) rfl))
      (Bidegree.mono (a := (0,4)) (by decide) (mul_mem dw dw rfl))
  have dT : T ∈ block j (0,4) :=
    (block j _).smul_mem (-2 : ℝ) (Bidegree.mono (a := (0,3)) (by decide) (mul_mem du dw rfl))
  have eq (z : Point j) (d : ℝ) (hd : d^2 = D p j t z j) :
      test (separation p) d (v j z) i l ^ 2 = S z + d * T z := by
    change (d * u z - w z)^2 = _
    unfold S T
    rw [← hd]
    ring
  induction k with
  | zero =>
    exact ⟨_,_,constant 1 _,constant 0 _,fun _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨A,B,da,db,rel⟩ := ih
    have add : ((k,4*k) : Degree)+(1,4) = (k+1,4*(k+1)) := by
      ext <;> simp
      omega
    have top : T ∈ block j (1,4) := Bidegree.mono (a := (0,4)) (by decide) dT
    refine ⟨fun z => A z * S z + B z * (D p j t z j * T z),
      fun z => A z * T z + B z * S z,
      (block j _).add_mem (mul_mem da dS add) (mul_mem db (mul_mem dD dT rfl) add),
      (block j _).add_mem (mul_mem da top add) (mul_mem db dS add),?_⟩
    intro z d hd
    simp only [Nat.mul_succ,pow_add,rel z d hd,eq z d hd]
    rw [← hd]
    ring


/-- The two coefficients after removing the anchor radical. -/
theorem expand (p : Fin n → Space) (t : ℝ) (j : Fin n) :
    let k := exponent n
    ∃ A B : Point j → ℝ, A ∈ block j (k,4*k) ∧ B ∈ block j (k,4*k) ∧
      ∀ z d, d^2 = D p j t z j →
        margin (separation p) d (v j z) = A z + d*B z := by
  let k := exponent n
  let a : Degree := (k,4*k)
  choose A B da db eq using fun i l => expand_pair p t j i l k
  let H (z : Point j) := 2*(n : ℝ)^2 * 2^(2*k) * (D p j t z j ^ k * total (v j z)^2)
  have hH : H ∈ block j a := by
    have hd := Bidegree.pow (square_row (p := p) (t := t) (j := j) j) k
    have ht := Bidegree.pow (total_mem j) 2
    have le : k • ((1,0) : Degree) + 2 • ((0,k) : Degree) ≤ a := by
      unfold a
      constructor <;> simp
      omega
    exact (block j a).smul_mem (2*(n : ℝ)^2 * 2^(2*k)) (Bidegree.mono le (Bidegree.mul hd ht))
  have sums (Q : Fin n → Fin n → Point j → ℝ) (dQ : ∀ i l, Q i l ∈ block j a) :
      (fun z => ∑ i, ∑ l, Q i l z) ∈ block j a :=
    sum_mem (fun i z => ∑ l, Q i l z) fun i => sum_mem _ (dQ i)
  refine ⟨fun z => H z - ∑ i, ∑ l, A i l z,fun z => -(∑ i, ∑ l, B i l z),
    (block j a).sub_mem hH (sums A da),(block j a).neg_mem (sums B db),?_⟩
  intro z d hd
  change 2 * (n : ℝ)^2 * (2*d)^(2*k) * total (v j z) ^ 2 -
      (∑ i, ∑ l, test (separation p) d (v j z) i l ^ (2*k)) = _
  simp only [H,eq _ _ z d hd,sum_add_distrib,← mul_sum,mul_pow,pow_mul d,hd]
  ring

end
end Max.Hypotheses.PolyMax.Sheet.Orthant
