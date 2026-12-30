import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixShift

/-! # The stabilizer of a component through a rational point

Two independent translations would put arbitrarily many points of a line
on the component. A linear equation containing that line and missing the
point obtained by the second translation cuts the component properly.
The product bound with the same prime at all sample points rules this out.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixStabilizer

open MvPolynomial SixDegree SixPrime SixShift

set_option autoImplicit false
noncomputable section

variable {f g : Poly} {x u v : Point} {J : Ideal Poly}

theorem along (hx : J ≤ point x) (hu : moved u J = J) (n : ℕ) :
    J ≤ point (x + n • u) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc]
    simpa only [hu] using through u ih

theorem line_eq (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (hp : J.IsPrime) (hc : equations f g ≤ J) (hx : J ≤ point x)
    (hu : moved u J = J) (ne : u ≠ 0)
    {R : Poly} (deg : R.totalDegree ≤ 1) (vanish : ∀ n : ℕ, eval (x + n • u) R = 0) :
    R ∈ J := by
  by_contra escape
  let n := f.totalDegree * g.totalDegree + 1
  have inj : Function.Injective (fun i : Fin n => x + i.val • u) := by
    intro i j eq
    obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
    have e := congrFun (add_left_cancel eq : i.val • u = j.val • u) k
    simp only [Pi.smul_apply, nsmul_eq_mul] at e
    exact Fin.ext (Nat.cast_inj.mp (mul_right_cancel₀ hk e))
  have h : SixBundle.Family f g 1 (fun i : Fin n => x + i.val • u)
      (fun _ => J) (fun _ => R) :=
    ⟨fun _ => hp, fun _ _ _ => rfl, fun _ => hc, fun _ => along hx hu _,
      fun _ _ _ => @inj _ _, fun _ => escape, fun _ _ _ => rfl,
      fun _ => vanish _, fun _ => deg⟩
  have b := SixCut.bound hf hg cop h
  rw [Fintype.card_fin, mul_one] at b
  exact Nat.not_succ_le_self _ b

def form (x u : Point) (i j : Fin 3) : Poly :=
  C (u i) * (X j - C (x j)) - C (u j) * (X i - C (x i))

theorem degree_form (x u : Point) (i j : Fin 3) : (form x u i j).totalDegree ≤ 1 := by
  have h (a b : Fin 3) : (C (u a) * (X b - C (x b)) : Poly).totalDegree ≤ 1 := by
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
  exact (totalDegree_sub _ _).trans (max_le (h i j) (h j i))

/-- Every two translation symmetries have zero two by two minors. -/
theorem dependent (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (hp : J.IsPrime) (hc : equations f g ≤ J) (hx : J ≤ point x)
    (hu : moved u J = J) (hv : moved v J = J) (i j : Fin 3) :
    u i * v j = u j * v i := by
  by_cases ne : u = 0
  · simp [ne]
  have vanish (n : ℕ) : eval (x + n • u) (form x u i j) = 0 := by
    simp only [form, map_sub, map_mul, eval_X, eval_C, Pi.add_apply, Pi.mul_apply,
      nsmul_eq_mul, Pi.natCast_apply]
    ring
  have m := line_eq hf hg cop hp hc hx hu ne (degree_form x u i j) vanish
  have atv := through v hx
  rw [hv] at atv
  have e : eval (x + v) (form x u i j) = 0 := atv m
  simpa only [form, map_sub, map_mul, eval_X, eval_C, Pi.add_apply, add_sub_cancel_left,
    sub_eq_zero] using e

theorem scalar (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (hp : J.IsPrime) (hc : equations f g ≤ J) (hx : J ≤ point x)
    (hu : moved u J = J) (hv : moved v J = J) (ne : u ≠ 0) :
    ∃ t : ℚ, v = t • u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  change u i ≠ 0 at hi
  refine ⟨v i / u i, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, mul_comm (v i)]
  exact dependent hf hg cop hp hc hx hu hv i j

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixStabilizer
