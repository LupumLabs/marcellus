import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.PackedExpr

/-! # Wide bivariate sign checks in a ratio interval

The radial exponent fits in six bits. Write the other exponent in base 32
and use its quotient as the third packed coordinate, with variable y³².
This keeps the integer code identical and permits the previous kernel sign
theorem to check large degrees without any new arithmetic assumptions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentPack

open Packed PackedExpr

set_option autoImplicit false

/-- Replace the second exponent by its remainder and quotient. -/
def digits (d : D) : D := (d.1, d.2.1 % 32, d.2.1 / 32)

/-- An upper bound on the recoded exponents, retaining the old code. -/
def pad (p : Info) : Info :=
  ⟨(p.deg.1,31,p.deg.2.1 / 32),p.mass,p.code⟩

/-- The radius r is (23 + 41 y)/(41 + 23 y), with y positive and t unrestricted. -/
def chart (b : ℕ) : Context :=
  let Y := (0,1,0)
  let c := term b 1 0
  ⟨term b 23 0 + term b 41 Y,term b 1 (1,0,0),c,term b 41 0 + term b 23 Y,c,c⟩

/-- A sign test for expressions in two variables only. -/
def Pass (b : ℕ) (e : E) : Prop :=
  let p := (compile b (chart b) e).p
  p.deg.2.2 = 0 ∧ Valid b (pad p)

instance (b : ℕ) (e : E) : Decidable (Pass b e) := by unfold Pass; infer_instance

noncomputable section

variable {b : ℕ} {p : Info} {r t y x : ℝ}

/-- The input chart strictly contains the closed range [9/16,16/9]. -/
structure Band (r : ℝ) : Prop where
  lower : 23 < 41 * r
  upper : 23 * r < 41

theorem Band.pos (a : Band r) : 0 < r := by linarith [a.lower]

private theorem same (d : D) (h : d.2.2 = 0) : key (digits d) = key d := by
  simp only [key,digits,h]
  omega

private theorem real (t y : ℝ) (d : D) :
    value (t,y,y ^ 32) (digits d) = value (t,y,1) d := by
  simp only [value,digits,one_pow,mul_one,← pow_mul,mul_assoc,← pow_add,Nat.mod_add_div]

theorem recode (h : Correct b (t,y,1) x p) (z : p.deg.2.2 = 0) :
    Correct b (t,y,y ^ 32) x (pad p) := by
  obtain ⟨ι,fi,d,c,hdeg,mass,code,eq⟩ := h
  refine ⟨ι,fi,fun i => digits (d i),c,?_,mass,?_,?_⟩
  · intro i
    exact ⟨(hdeg i).1,Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 32)),
      Nat.div_le_div_right (hdeg i).2.1⟩
  · have nz (i) : (d i).2.2 = 0 := Nat.eq_zero_of_le_zero ((hdeg i).2.2.trans_eq z)
    simp only [same _ (nz _)]
    exact code
  simpa only [real] using eq

private theorem realizes (b : ℕ) (t : ℝ) (h : r * (41 + 23 * y) = 23 + 41 * y) :
    Realizes b (chart b) (t,y,1) (r,t,1) (41 + 23 * y,1,1) := by
  have x := single b 1 (t,y,1) (1,0,0)
  have a := single b 41 (t,y,1) (0,1,0)
  have c := single b 23 (t,y,1) (0,1,0)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [chart]
  · simpa [value,h] using (const b 23 (t,y,1)).add a
  · simpa [value] using x
  · simpa using const b 1 (t,y,1)
  · simpa [value] using (const b 41 (t,y,1)).add c
  · simpa using const b 1 (t,y,1)
  simpa using const b 1 (t,y,1)

theorem positive {e : E} (hr : Band r) (ht : 0 < t) (test : Pass b e) :
    0 < eval (r,t,1) e := by
  let y := (41 * r - 23) / (41 - 23 * r)
  have a := sub_pos.mpr hr.lower
  have c := sub_pos.mpr hr.upper
  have hy : 0 < y := div_pos a c
  have eq : r * (41 + 23 * y) = 23 + 41 * y := by
    have mul : y * (41 - 23 * r) = 41 * r - 23 := div_mul_cancel₀ _ c.ne'
    linear_combination -mul
  have cor := (realizes b t eq).correct e
  have good := (recode cor test.1).sign test.2 ht.le hy.le (pow_nonneg hy.le 32)
  have m := good.2 ht hy (pow_pos hy 32)
  exact pos_of_mul_pos_left m (by unfold value; positivity)

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SegmentPack
