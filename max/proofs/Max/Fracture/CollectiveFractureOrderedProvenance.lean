import Max.Fracture.CollectiveFractureRetainGeometry

/-! Provenance of open-cell winners and the stiffness order of nested spans. -/

namespace Max.CollectiveFracture

set_option autoImplicit false

open RetainGeometry

namespace Response

private noncomputable def coefficients (q : Response) : Quadratic :=
  ⟨(q.stiffness : ℝ) / 2, -(q.stiffness : ℝ) * (q.center : ℝ),
    (q.lower : ℝ) + (q.stiffness : ℝ) * (q.center : ℝ) ^ 2 / 2⟩

private theorem coefficients_val (q : Response) (x : ℝ) :
    (q.coefficients).val x = q.eval x := by
  simp only [coefficients, Quadratic.val, eval]
  ring

theorem eq_of_eval_on_open {p q : Response} {l r : ℝ} (hlr : l < r)
    (agrees : ∀ x : ℝ, l < x → x < r → p.eval x = q.eval x) : p = q := by
  have equal : p.coefficients = q.coefficients := quad_eq_on_open hlr (by
    intro x hl hr
    rw [coefficients_val, coefficients_val, agrees x hl hr])
  have hstiffness : p.stiffness = q.stiffness := by
    have h := congrArg Quadratic.a equal
    change (p.stiffness : ℝ) / 2 = (q.stiffness : ℝ) / 2 at h
    exact_mod_cast (show (p.stiffness : ℝ) = (q.stiffness : ℝ) by linarith)
  have hcenter : p.stiffness * p.center = q.stiffness * q.center := by
    have h := congrArg Quadratic.b equal
    change -(p.stiffness : ℝ) * (p.center : ℝ) = -(q.stiffness : ℝ) * (q.center : ℝ) at h
    exact_mod_cast (show (p.stiffness : ℝ) * p.center = (q.stiffness : ℝ) * q.center by
      simp only [neg_mul, neg_inj] at h
      exact h)
  have hoffset := congrArg Quadratic.c equal
  cases p with
  | constant c =>
    cases q with
    | constant d =>
      have h : (c : ℝ) = (d : ℝ) := by simpa [coefficients, stiffness, lower] using hoffset
      have same : c = d := by exact_mod_cast h
      subst d
      rfl
    | quadratic k m d hk =>
      exact (hk.ne' (by simpa [stiffness] using hstiffness.symm)).elim
  | quadratic k m c hk =>
    cases q with
    | constant d =>
      exact (hk.ne' (by simpa [stiffness] using hstiffness)).elim
    | quadratic j n d hj =>
      have same : k = j := hstiffness
      subst j
      have mids : k * m = k * n := hcenter
      have same := mul_left_cancel₀ hk.ne' mids
      subst n
      have h : (c : ℝ) = (d : ℝ) := by
        simpa [coefficients, stiffness, center, lower] using hoffset
      have same : c = d := by exact_mod_cast h
      subst d
      rfl

/-- Strictly enclosing activity forces the inner quadratic to be stiffer. -/
theorem stiffness_lt_of_encloses {outer inner : Response} {x y z : ℝ}
    (hxy : x < y) (hyz : y < z)
    (left : outer.eval x < inner.eval x) (middle : inner.eval y < outer.eval y)
    (right : outer.eval z < inner.eval z) : outer.stiffness < inner.stiffness := by
  let diff (t : ℝ) := outer.eval t - inner.eval t
  have hleft : diff x < 0 := sub_neg.mpr left
  have hmiddle : 0 < diff y := sub_pos.mpr middle
  have hright : diff z < 0 := sub_neg.mpr right
  have identity : (z - y) * diff x + (y - x) * diff z - (z - x) * diff y =
      ((outer.stiffness : ℝ) - inner.stiffness) / 2 * (y - x) * (z - y) * (z - x) := by
    simp only [diff, eval]
    ring
  have sign : (z - y) * diff x + (y - x) * diff z - (z - x) * diff y < 0 := by
    have l := mul_neg_of_pos_of_neg (sub_pos.mpr hyz) hleft
    have r := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hright
    have m := mul_pos (sub_pos.mpr (hxy.trans hyz)) hmiddle
    linarith
  by_contra! h
  have hs : 0 ≤ (outer.stiffness : ℝ) - inner.stiffness := by exact_mod_cast sub_nonneg.mpr h
  have rhs := mul_nonneg
    (mul_nonneg (mul_nonneg (div_nonneg hs (by norm_num : (0 : ℝ) ≤ 2)) (sub_pos.mpr hxy).le)
      (sub_pos.mpr hyz).le) (sub_pos.mpr (hxy.trans hyz)).le
  rw [identity] at sign
  exact (not_lt_of_ge rhs) sign

/-- Two full-line quadratics cannot be strict winners in the order `p,q,p,q`. -/
theorem no_strict_alternation {p q : Response} {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : p.eval a < q.eval a) (hb : q.eval b < p.eval b)
    (hc : p.eval c < q.eval c) (hd : q.eval d < p.eval d) : False :=
  lt_asymm (stiffness_lt_of_encloses hab hbc ha hb hc)
    (stiffness_lt_of_encloses hbc hcd hb hc hd)

end Response

namespace Envelope

/-- Source pairs with the same sum response agree componentwise if the sum
is active on a nonempty open interval of the supplied envelopes.
An isolated tie can admit multiple source pairs. -/
theorem active_pair_unique {a b : Envelope} {p q p' q' : Response} {l r : ℝ}
    (hlr : l < r) (hp : p ∈ a.branches) (hq : q ∈ b.branches)
    (hp' : p' ∈ a.branches) (hq' : q' ∈ b.branches)
    (same : p.add q = p'.add q')
    (active : ∀ x : ℝ, l < x → x < r → (p.add q).eval x = a.eval x + b.eval x) :
    p = p' ∧ q = q' := by
  have components (x : ℝ) (hl : l < x) (hr : x < r) :
      p.eval x = p'.eval x ∧ q.eval x = q'.eval x := by
    have h := active x hl hr
    have h' := h
    rw [Response.eval_add] at h
    rw [same, Response.eval_add] at h'
    have lap := a.eval_le_of_mem hp x
    have lap' := a.eval_le_of_mem hp' x
    have lbq := b.eval_le_of_mem hq x
    have lbq' := b.eval_le_of_mem hq' x
    exact ⟨by linarith, by linarith⟩
  exact ⟨Response.eq_of_eval_on_open hlr (fun x hl hr => (components x hl hr).1),
    Response.eq_of_eval_on_open hlr (fun x hl hr => (components x hl hr).2)⟩

private def well : Response := .quadratic 2 0 0 (by decide)
private def tail : Response := .constant 1
private def capped : Envelope := ⟨tail, [well]⟩

/-- At a cut the two crossed pairs have the same winning sum, with different sources. -/
theorem tie_does_not_identify_sources :
    well ∈ capped.branches ∧ tail ∈ capped.branches ∧
    well.add tail = tail.add well ∧
    (well.add tail).eval (1 : ℚ) = capped.eval (1 : ℚ) + capped.eval (1 : ℚ) ∧
    well ≠ tail := by
  decide +kernel

end Envelope

end Max.CollectiveFracture

/-- info: 'Max.CollectiveFracture.Envelope.active_pair_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CollectiveFracture.Envelope.active_pair_unique
