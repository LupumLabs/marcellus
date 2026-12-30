import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeHermite

/-! # The two-by-two system only needs its nonsingular locus

The difference of squares of the two determinant products is polynomial.
It can vanish for some regular systems too. One nonzero value proves
density of its complement along a prescribed straight path in slope space.
Only a neighborhood of the starting configuration must be physical.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeGeneric

open ModeHermite ModeChord ModeSlope ModeCanonical DependOpen DependPath Exclusion
open Filter Topology

set_option autoImplicit false
noncomputable section

def sqEntry (p r : ℝ) := (p ^ 2 + 1) ^ 3 * (2 - 3 * p ^ 2 + 5 * p * r) ^ 2

def witness (p q r s : ℝ) := sqEntry r p * sqEntry q s - sqEntry p r * sqEntry s q

variable {p q r s : ℝ}

theorem square_entry (p r : ℝ) : sqEntry p r = entry p r ^ 2 := by
  rw [ModeHermite.factor,sqEntry,mul_pow,← square,← pow_mul,← pow_mul]

theorem invertible (h : witness p q r s ≠ 0) : det p q r s ≠ 0 := by
  rw [witness,square_entry,square_entry,square_entry,square_entry,← mul_pow,← mul_pow] at h
  exact fun z => h (sub_eq_zero.mpr (congrArg (fun a : ℝ => a ^ 2) (sub_eq_zero.mp z)))

private theorem along {P R : ℝ → ℝ} (hp : Fraction P) (hr : Fraction R) :
    Fraction (fun t => sqEntry (P t) (R t)) :=
  (((hp.pow 2).add (.const 1)).pow 3).mul
    ((((Fraction.const 2).sub ((Fraction.const 3).mul (hp.pow 2))).add
      (((Fraction.const 5).mul hp).mul hr)).pow 2)

private theorem chart {P Q : ℝ → ℝ} (hp : Fraction P) (hq : Fraction Q)
    (ne : P 0 ≠ Q 0) : ContinuousAt (fun t => mark (P t) (Q t)) 0 :=
  ((hp.continuous.sub hq.continuous).inv₀ (sub_ne_zero.mpr ne)).smul
    (hp.continuous.prodMk_nhds continuousAt_const)

/-- A single failure suffices to produce a failure with nonsingular scalar system. -/
theorem generic (no : ¬Separates) :
    ∃ p q r s, p ≠ q ∧ r ≠ s ∧ (p - r) * (q - s) < 0 ∧ witness p q r s ≠ 0 ∧
      Failure (mark p q) (mark r s) 0 e := by
  obtain ⟨p,q,r,s,a,b,_,bad⟩ := failure no
  let f (x t : ℝ) := (1 - t) * x
  let g (t : ℝ) := f q t + t
  have hf (x) : Fraction (f x) := ((Fraction.const 1).sub .arg).mul (.const x)
  have hg : Fraction g := (hf q).add .arg
  have nz := (((along (hf r) (hf p)).mul (along hg (hf s))).sub
    ((along (hf p) (hf r)).mul (along (hf s) hg))).frequent
    (by norm_num [f,g,sqEntry])
  have ha : f p 0 ≠ g 0 := by simpa [f,g] using a
  have hb : f r 0 ≠ f s 0 := by simpa [f] using b
  have bad₀ : Failure (mark (f p 0) (g 0)) (mark (f r 0) (f s 0)) 0 e := by
    simpa [f,g] using bad
  have hp := bad₀.near (X := fun _ => 0) (Y := fun _ => e)
    (chart (hf p) hg ha) (chart (hf r) (hf s) hb) continuousAt_const continuousAt_const
  have h₁ := ((hf p).continuous.ne_iff_eventually_ne hg.continuous).mp ha
  have h₂ := ((hf r).continuous.ne_iff_eventually_ne (hf s).continuous).mp hb
  obtain ⟨t,k,u,v,h⟩ := (nz.and_eventually (h₁.and (h₂.and hp))).exists
  exact ⟨_,_,_,_,u,v,(opposite u v).mpr ⟨h.ne,h.opp⟩,k,h⟩

/-- Open slope problem with the singular polynomial hypersurface removed. -/
def Regular : Prop := ∀ p q r s : ℝ, p ≠ q → r ≠ s → (p-r)*(q-s) < 0 →
  witness p q r s ≠ 0 → ∃ W, Support W p q r s

theorem regular_iff : Separates ↔ Regular := by
  refine ⟨fun h _ _ _ _ a b str _ => ordered_iff.mp h _ _ _ _ a b str, ?_⟩
  intro h
  by_contra no
  obtain ⟨p,q,r,s,a,b,str,nz,bad⟩ := generic no
  obtain ⟨W,hw⟩ := h p q r s a b str nz
  exact bad.fail ⟨_,(support_iff a b).mp hw⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeGeneric
