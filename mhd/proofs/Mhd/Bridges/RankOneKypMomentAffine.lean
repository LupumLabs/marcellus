import Mhd.Bridges.RankOneKypMomentBernstein

/-! Bidegree (6,3) certificate for a common affine field in the transverse parameter. -/

namespace Mhd.RankOneKypMomentCover.Affine

open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open Mhd.Certificates.PositiveDefinite

private abbrev Mat := Fin 8 → Fin 8 → ℤ

/-- The two global weights at tick `k`, with the grid denominator cleared. -/
private def blend (k : ℕ) (p q : Mat) (r s : Fin 8) : ℤ :=
  (7 * 192000 - 15 * (k : ℤ)) * p r s + (15 * (k : ℤ) - 3 * 192000) * q r s

private def convolve (lo hi : Fin 3 → Mat) : Fin 4 → Mat :=
  ![lo 0, lo 1 + hi 0, lo 2 + hi 1, hi 2]

/-- Multiply the quadratic transverse expansion by each affine weight.
Only the two adjacent coefficients contribute at interior indices. -/
def coeff (c : Cell) (a b : Bernstein.Form) (i : Fin 7) (j : Fin 4) (r s : Fin 8) : ℤ :=
  let atTick := fun k l => blend k (Bernstein.coeff c a i l) (Bernstein.coeff c b i l)
  convolve (atTick c.t.lo.val) (atTick c.t.hi.val) j r s

private theorem quad_add (p q : Mat) (x : Fin 8 → ℝ) :
    quad (p + q) x = quad p x + quad q x := by
  simp only [quad, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

private theorem quad_blend (k : ℕ) (p q : Mat) (x : Fin 8 → ℝ) :
    quad (blend k p q) x = (7 * 192000 - 15 * (k : ℝ)) * quad p x +
      (15 * (k : ℝ) - 3 * 192000) * quad q x := by
  simp only [quad, blend, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
    Int.cast_ofNat, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

private theorem quad_convolve (lo hi : Fin 3 → Mat) (u v : ℝ) (x : Fin 8 → ℝ) :
    ∑ j : Fin 4, v^j.val * u^(3-j.val) * quad (convolve lo hi j) x =
      ∑ j : Fin 3, v^j.val * u^(2-j.val) * (u * quad (lo j) x + v * quad (hi j) x) := by
  simp [Fin.sum_univ_four, Fin.sum_univ_three, convolve, quad_add]
  ring

noncomputable def cubic (f : Fin 4 → ℝ) (u v : ℝ) : ℝ :=
  ∑ j : Fin 4, v^j.val * u^(3-j.val) * f j

theorem transverse_congr (ρ c d : Span) (A B : Bernstein.Form) (i : Fin 7)
    (x : Fin 8 → ℝ) {u v p q : ℝ} (hs : u + v = p + q)
    (ht : u*c.lo.val + v*c.hi.val = p*d.lo.val + q*d.hi.val) :
    cubic (fun j => quad (coeff ⟨ρ,c⟩ A B i j) x) u v =
      cubic (fun j => quad (coeff ⟨ρ,d⟩ A B i j) x) p q := by
  have expand (s : Span) (a b : ℝ) :
      cubic (fun j => quad (coeff ⟨ρ,s⟩ A B i j) x) a b =
        ((a+b)*(7*192000) - 15*(a*s.lo.val+b*s.hi.val)) *
          (∑ j : Fin 3, b^j.val * a^(2-j.val) * quad (Bernstein.coeff ⟨ρ,s⟩ A i j) x) +
        (15*(a*s.lo.val+b*s.hi.val) - (a+b)*(3*192000)) *
          (∑ j : Fin 3, b^j.val * a^(2-j.val) * quad (Bernstein.coeff ⟨ρ,s⟩ B i j) x) := by
    unfold cubic
    delta coeff
    simp only [quad_convolve, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [quad_blend, quad_blend]
    ring
  rw [expand, expand, hs, ht, Bernstein.transverse_congr ρ c d A i x hs ht,
    Bernstein.transverse_congr ρ c d B i x hs ht]

/-- Multiplication by the homogeneous unit gives the five degree-four coefficients. -/
def elevated (c : Cell) (A B : Bernstein.Form) (i : Fin 7) : Fin 5 → Mat :=
  let f := coeff c A B i
  ![f 0, f 0 + f 1, f 1 + f 2, f 2 + f 3, f 3]

-- Four evaluations determine each cubic. Doubling the child weights clears the midpoint division.
private theorem cubic_positive (f g h : Fin 4 → ℝ)
    (hf : 0 < f 0 ∧ 0 < f 0 + f 1 ∧ 0 < f 1 + f 2 ∧ 0 < f 2 + f 3 ∧ 0 < f 3)
    (hl : ∀ u v, cubic g (2*u) (2*v) = cubic f (2*u+v) v)
    (hr : ∀ u v, cubic h (2*u) (2*v) = cubic f u (u+2*v)) :
    (∀ j, 0 < g j) ∧ (∀ j, 0 < h j) := by
  have left := And.intro (hl 1 0) (And.intro (hl 0 1) (And.intro (hl 1 1) (hl 1 (-1))))
  have right := And.intro (hr 1 0) (And.intro (hr 0 1) (And.intro (hr 1 1) (hr 1 (-1))))
  simp [cubic, Fin.sum_univ_four] at left right
  constructor
  · intro j
    fin_cases j <;> simp <;> linarith only [left, hf]
  · intro j
    fin_cases j <;> simp <;> linarith only [right, hf]

/-- Elevated positivity need not imply cubic positivity on the parent.
It does imply all eight original cubic checks on the two halves. -/
theorem elevated_midpoint {ρ t : Span} {A B : Bernstein.Form} {i : Fin 7} (m : Aeneas.Std.U32)
    (hm : 2 * m.val = t.lo.val + t.hi.val)
    (h : ∀ j, check (elevated ⟨ρ,t⟩ A B i j) = true) :
    (∀ j, check (coeff ⟨ρ,⟨t.lo,m⟩⟩ A B i j) = true) ∧
    (∀ j, check (coeff ⟨ρ,⟨m,t.hi⟩⟩ A B i j) = true) := by
  have hmid : 2 * (m.val : ℝ) = t.lo.val + t.hi.val := by exact_mod_cast hm
  have both (x : Fin 8 → ℝ) (hx : x ≠ 0) :=
    cubic_positive (fun j => quad (coeff ⟨ρ,t⟩ A B i j) x)
      (fun j => quad (coeff ⟨ρ,⟨t.lo,m⟩⟩ A B i j) x)
      (fun j => quad (coeff ⟨ρ,⟨m,t.hi⟩⟩ A B i j) x)
      (by
        have hp (j : Fin 5) := quad_pos (h j) x hx
        simpa [elevated, quad_add] using
          And.intro (hp 0) (And.intro (hp 1) (And.intro (hp 2) (And.intro (hp 3) (hp 4)))))
      (fun u v => transverse_congr ρ ⟨t.lo,m⟩ t A B i x (by ring) (by
        dsimp
        linear_combination v * hmid))
      (fun u v => transverse_congr ρ ⟨m,t.hi⟩ t A B i x (by ring) (by
        dsimp
        linear_combination u * hmid))
  exact ⟨fun j => check_iff.mpr fun x hx => (both x hx).1 j,
    fun j => check_iff.mpr fun x hx => (both x hx).2 j⟩

/-- A midpoint split preserves all four matrix checks at the given speed index. -/
theorem midpoint {ρ t : Span} {A B : Bernstein.Form} {i : Fin 7} (m : Aeneas.Std.U32)
    (hm : 2 * m.val = t.lo.val + t.hi.val)
    (h : ∀ j, check (coeff ⟨ρ,t⟩ A B i j) = true) :
    (∀ j, check (coeff ⟨ρ,⟨t.lo,m⟩⟩ A B i j) = true) ∧
    (∀ j, check (coeff ⟨ρ,⟨m,t.hi⟩⟩ A B i j) = true) := by
  apply elevated_midpoint m hm
  intro j
  apply check_iff.mpr
  intro x hx
  have pos (l : Fin 4) := quad_pos (h l) x hx
  fin_cases j <;> simp [elevated, quad_add] <;> first | apply pos | exact add_pos (pos _) (pos _)

/-- Adjacent speed intervals share the same endpoint row, with unchanged global controls. -/
theorem speed_join (ρ σ t : Span) (A B : Bernstein.Form) (h : ρ.hi = σ.lo) :
    coeff ⟨ρ,t⟩ A B 6 = coeff ⟨σ,t⟩ A B 0 := by
  funext j r s
  simp only [coeff, Bernstein.speed_join ρ σ t _ _ h]

private theorem mix_coeff {ρ σ : Span} {p q : ℤ}
    (h : Bernstein.speedIdentity ρ σ p q = true) (t : Span) (A B : Bernstein.Form)
    (j : Fin 4) (r s : Fin 8) :
    p * coeff ⟨ρ,t⟩ A B 5 j r s + q * coeff ⟨σ,t⟩ A B 1 j r s =
      6 * (p+q) * coeff ⟨σ,t⟩ A B 0 j r s := by
  have mix (k : ℕ) (l : Fin 3) :
      p * blend k (Bernstein.coeff ⟨ρ,t⟩ A 5 l) (Bernstein.coeff ⟨ρ,t⟩ B 5 l) r s +
      q * blend k (Bernstein.coeff ⟨σ,t⟩ A 1 l) (Bernstein.coeff ⟨σ,t⟩ B 1 l) r s =
      6 * (p+q) * blend k (Bernstein.coeff ⟨σ,t⟩ A 0 l) (Bernstein.coeff ⟨σ,t⟩ B 0 l) r s := by
    unfold blend
    linear_combination (7*192000 - 15*(k : ℤ)) * Bernstein.speed_mix h t A l r s +
      (15*(k : ℤ) - 3*192000) * Bernstein.speed_mix h t B l r s
  fin_cases j <;> simp [coeff, convolve]
  · exact mix _ _
  · linear_combination mix t.lo.val 1 + mix t.hi.val 0
  · linear_combination mix t.lo.val 2 + mix t.hi.val 1
  · exact mix _ _

/-- The verified derivative identity transfers the neighboring speed checks
to their common face, independently at each transverse index. -/
theorem speed_mix {ρ σ t : Span} {A B : Bernstein.Form} {p q : ℤ}
    (h : Bernstein.speedIdentity ρ σ p q = true) (hp : 0 < p) (hq : 0 < q)
    (hl : ∀ j, check (coeff ⟨ρ,t⟩ A B 5 j) = true)
    (hr : ∀ j, check (coeff ⟨σ,t⟩ A B 1 j) = true) :
    ∀ j, check (coeff ⟨σ,t⟩ A B 0 j) = true := by
  intro j
  apply check_iff.mpr
  intro x hx
  have eq : (p : ℝ) * quad (coeff ⟨ρ,t⟩ A B 5 j) x +
      q * quad (coeff ⟨σ,t⟩ A B 1 j) x =
      6 * ((p : ℝ)+q) * quad (coeff ⟨σ,t⟩ A B 0 j) x := by
    simp only [quad, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have he := congrArg (Int.cast (R := ℝ)) (mix_coeff h t A B j (min r s) (max r s))
    push_cast at he
    linear_combination (x r * x s) * he
  have hp' := Int.cast_pos (R := ℝ) |>.mpr hp
  have hq' := Int.cast_pos (R := ℝ) |>.mpr hq
  apply pos_of_mul_pos_right _ (show (0 : ℝ) ≤ 6 * ((p : ℝ)+q) by positivity)
  rw [← eq]
  exact add_pos (mul_pos hp' (quad_pos (hl j) x hx)) (mul_pos hq' (quad_pos (hr j) x hx))

private noncomputable def width (s : Span) : ℝ := 192000 * ((s.hi.val : ℝ) - s.lo.val)

private theorem interpolate (s : Span) (t : ℝ) (p q : Mat) (x : Fin 8 → ℝ) :
    (s.hi.val - 192000*t) * quad (blend s.lo.val p q) x +
      (192000*t - s.lo.val) * quad (blend s.hi.val p q) x =
    width s * ((7-15*t) * quad p x + (15*t-3) * quad q x) := by
  rw [quad_blend, quad_blend, width]
  ring

private theorem transverse (c : Cell) (a b : Bernstein.Form) (i : Fin 7) (t : ℝ)
    (x : Fin 8 → ℝ) :
    ∑ j : Fin 4, basis c.t t 3 j.val * quad (coeff c a b i j) x =
      ∑ j : Fin 3, basis c.t t 2 j.val * (width c.t *
        ((7-15*t) * quad (Bernstein.coeff c a i j) x +
          (15*t-3) * quad (Bernstein.coeff c b i j) x)) := by
  unfold basis
  delta coeff
  simp only [quad_convolve, interpolate]

variable {c : Cell} {a b : Bernstein.Form} {ρ t : ℝ}

/-- Exact homogeneous expansion, retaining the additional transverse grid factor. -/
private theorem expansion (c : Cell) (a b : Bernstein.Form) (t : ℝ) (hd : 0 < 120*ρ*(7-5*ρ))
    (x : Fin 8 → ℝ) :
    ∑ i : Fin 7, ∑ j : Fin 4, basis c.rho ρ 6 i.val * basis c.t t 3 j.val *
      quad (coeff c a b i j) x =
    width c.t * (Bernstein.scale c * (120*ρ*(7-5*ρ)))^2 *
      ((7-15*t)*Bernstein.eval a ρ t x + (15*t-3)*Bernstein.eval b ρ t x) := by
  have factor (w u p q : ℝ) :
      w * u * ((7-15*t)*p + (15*t-3)*q) =
        w * ((7-15*t)*(u*p) + (15*t-3)*(u*q)) := by ring
  rw [factor, ← Bernstein.expansion c a t hd x, ← Bernstein.expansion c b t hd x]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [transverse]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The 28 integer matrix checks imply nonnegativity on the entire closed cell. -/
theorem checked_nonneg
    (hbox : c.rho.lo.val < c.rho.hi.val ∧ c.t.lo.val < c.t.hi.val)
    (h : Inside c ρ t) (hd : 0 < 120*ρ*(7-5*ρ))
    (hcoeff : ∀ i j, check (coeff c a b i j) = true) (x : Fin 8 → ℝ) :
    0 ≤ (7-15*t)*Bernstein.eval a ρ t x + (15*t-3)*Bernstein.eval b ρ t x := by
  have hw : 0 < width c.t := mul_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast hbox.2))
  have hb {s : Span} {z : ℝ} (hs : Contains s z) (n i : ℕ) : 0 ≤ basis s z n i :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hs.1) _) (pow_nonneg (sub_nonneg.mpr hs.2) _)
  apply nonneg_of_mul_nonneg_right _ (mul_pos hw (sq_pos_of_pos
    (mul_pos (Bernstein.scale_pos hbox) hd)))
  rw [← expansion c a b t hd x]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hb h.1 _ _) (hb h.2 _ _)) (quad_nonneg (hcoeff i j) x)

end Mhd.RankOneKypMomentCover.Affine
