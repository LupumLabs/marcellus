import Max.Hypotheses.PolyMax.Scratch.Diagonal.GramRays
import Max.Hypotheses.PolyMax.Scratch.Diagonal.PairBlocks

/-! # Two successive limits for the signed Gram matrix

First take the collision limit at distinct positive speeds. The
pivot sum clears the only remaining possible pole. Now coalesce the
speeds in this limiting matrix. The squared mean kills a mismatch
at the pivot, and every other sign mismatch kills a factor of the
remaining product. The diagonal coefficient is −4 for either pivot
sign before multiplying by its cubed strength and the residual product.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.GramLimit

open Finset Signs Collision Coordinates Filter Topology PairBlocks
set_option autoImplicit false
noncomputable section

def coeff (x y w : ℝ) :=
  Secant.mean x y ^ 2 * ((x+y)*Secant.mean x y -
    (x^2+x*y+y^2)/(2*x^3*y^3)*w^2)

theorem block (x y w : ℝ) : (GramRays.block x y w).det =
    Secant.mean x y ^ 2 * (Secant.mean x y - Secant.slope x y * w^2) := by
  norm_num [GramRays.block,Matrix.det_fin_three,axis,PiLp.single_apply,
    show (0:Index) ≠ 1 by decide,show (0:Index) ≠ 2 by decide,
    show (1:Index) ≠ 2 by decide,show (1:Index) ≠ 0 by decide,
    show (2:Index) ≠ 0 by decide,show (2:Index) ≠ 1 by decide]
  ring

theorem cancelled {x y : ℝ} (nz : x+y ≠ 0) (w : ℝ) :
    (x+y)*(GramRays.block x y w).det = coeff x y w := by
  rw [block,coeff,Secant.slope]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem unit {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    coeff x y 2 = if x = y then -4 else 0 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [coeff,Secant.mean]

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Space}
  {a b : ℝ} {s u : Finset I}

omit [Fintype I] in
theorem pivot_guard (j : I) (ha : 0 < a) (hb : 0 < b) (sep : a = b → s = u) :
    sign s j * a + sign u j * b ≠ 0 := by
  intro eq
  have same : s = u := by
    apply sep
    rcases Principal.values s j with e|e <;> rcases Principal.values u j with h|h <;>
      rw [e,h] at eq <;> linarith
  subst u
  rcases Principal.values s j with e|e <;> rw [e] at eq <;> linarith

def main (p : I → Space) (q : I → ℝ) (j : I) (s u : Finset I) (a b : ℝ) :=
  rest p j s u * q j ^ 3 * coeff (sign s j*a) (sign u j*b) (a+b)

def diag (p : I → Space) (q : I → ℝ) (j : I) (s : Finset I) :=
  rest p j s s * q j ^ 3 * (-4)

theorem weight (p : I → Space) (j : I) (s u : Finset I) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t => Weight.joint p (atRay p j s (a*t)) (atRay p j u (b*t)) / t)
      approach (𝓝 ((sign s j*a+sign u j*b)*rest p j s u)) := by
  have h (i : I) := (side_limit p j i s a).add (side_limit p j i u b)
  have lim := (tendsto_finsetProd (univ.erase j) (fun i _ => h i)).const_mul
    (sign s j*a + sign u j*b)
  refine lim.congr' ?_
  filter_upwards [pos] with t ht
  rw [Weight.joint,← mul_prod_erase _ _ (mem_univ j),origin p j s (mul_pos ha ht),
    origin p j u (mul_pos hb ht)]
  field_simp

theorem first (inj : Function.Injective p) (q : I → ℝ) (j : I)
    (ha : 0 < a) (hb : 0 < b) (sep : a = b → s = u) :
    Tendsto (fun t => t^8 * SignedKernel.value p q
      (atRay p j s (a*t)) (atRay p j u (b*t))) approach (𝓝 (main p q j s u a b)) := by
  have h := (weight p j s u ha hb).mul (GramRays.limit inj q j ha hb sep)
  have eq : (sign s j*a + sign u j*b)*rest p j s u *
      (q j • GramRays.block (sign s j*a) (sign u j*b) (a+b)).det = main p q j s u a b := by
    rw [Matrix.det_smul,Fintype.card_fin,main,← cancelled (pivot_guard j ha hb sep)]
    ring
  rw [eq] at h
  refine h.congr' ?_
  filter_upwards [pos] with t ht
  rw [Matrix.det_smul,Fintype.card_fin,SignedKernel.value]
  field_simp

theorem endpoint (p : I → Space) (q : I → ℝ) (j : I) (s u : Finset I) :
    main p q j s u 1 1 = if s = u then diag p q j s else 0 := by
  rw [main,mul_one,mul_one,one_add_one_eq_two,unit (Principal.values s j) (Principal.values u j)]
  by_cases e : s = u
  · subst u
    rw [if_pos rfl,if_pos rfl,diag]
  rw [if_neg e]
  by_cases same : sign s j = sign u j
  · have h : u ≠ PairBlocks.flip j s := fun eq => different s j (eq ▸ same)
    have z := vanishes p q j (Ne.symm e) h
    rw [pair,if_pos same] at z
    rw [if_pos same,(mul_eq_zero.mp z).resolve_right (by norm_num),zero_mul]
  rw [if_neg same,mul_zero]

theorem continuous {x y w : ℝ} {f g h : ℝ → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hf : Tendsto f approach (𝓝 x)) (hg : Tendsto g approach (𝓝 y))
    (hh : Tendsto h approach (𝓝 w)) :
    Tendsto (fun t => coeff (f t) (g t) (h t)) approach (𝓝 (coeff x y w)) := by
  have m := ((tendsto_const_nhds (x := (1:ℝ))).div (hf.pow 3) (pow_ne_zero _ hx)).add
    ((tendsto_const_nhds (x := (1:ℝ))).div (hg.pow 3) (pow_ne_zero _ hy)) |>.div_const 2
  have c := (((hf.pow 2).add (hf.mul hg)).add (hg.pow 2)).div
    (((hf.pow 3).const_mul 2).mul (hg.pow 3)) (by positivity)
  exact (m.pow 2).mul (((hf.add hg).mul m).sub (c.mul (hh.pow 2)))

theorem diagonal (p : I → Space) (q : I → ℝ) (j : I) (s u : Finset I)
    {f g : ℝ → ℝ} (hf : Tendsto f approach (𝓝 1)) (hg : Tendsto g approach (𝓝 1)) :
    Tendsto (fun t => main p q j s u (f t) (g t)) approach
      (𝓝 (if s = u then diag p q j s else 0)) := by
  have x : sign s j ≠ 0 := by unfold sign; split <;> norm_num
  have y : sign u j ≠ 0 := by unfold sign; split <;> norm_num
  rw [← endpoint]
  exact (continuous (mul_ne_zero x one_ne_zero) (mul_ne_zero y one_ne_zero)
    (hf.const_mul (sign s j)) (hg.const_mul (sign u j)) (hf.add hg)).const_mul _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.GramLimit
