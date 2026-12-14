import Navier.Analysis.HallStencil
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Real Fourier columns of the ambient Hall stencil

Magnetic components multiply a cosine and velocity components multiply a
sine. The phase is arbitrary, covering both real quadratures. For frequencies
between zero and π this convention has positive rephased symbol s = sin θ.
-/

namespace Navier.Analysis.Hall.Stencil

open Matrix Real
open scoped Polynomial

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n] {s θ : ℝ} {a b : ZMod n → ℝ}

def Waves (s : ℝ) (a b : ZMod n → ℝ) : Prop :=
  C n *ᵥ a = (-s) • b ∧ C n *ᵥ b = s • a

def cosine (n : ℕ) (θ φ : ℝ) (i : ZMod n) : ℝ := cos (i.val * θ + φ)
def sine (n : ℕ) (θ φ : ℝ) (i : ZMod n) : ℝ := sin (i.val * θ + φ)

private theorem shift {q : ℤ} (angle : n * θ = (q : ℝ) * (2 * π))
    (φ : ℝ) (i : ZMod n) (r : ℤ) :
    cosine n θ φ (i + r) = cos (i.val * θ + φ + r * θ) ∧
    sine n θ φ (i + r) = sin (i.val * θ + φ + r * θ) := by
  have h : (((i + r).val : ℤ) : ZMod n) = (((i.val : ℤ) + r : ℤ) : ZMod n) := by
    simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp h
  have hs : (i.val : ℝ) + r - (i + r).val = (n : ℝ) * k := by exact_mod_cast hk
  have he : i.val * θ + φ + r * θ =
      (i + r).val * θ + φ + ((k * q : ℤ) : ℝ) * (2 * π) := by
    rw [Int.cast_mul]
    linear_combination θ * hs + (k : ℝ) * angle
  rw [he, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

theorem fourier_waves {q : ℤ} (angle : n * θ = (q : ℝ) * (2 * π)) (φ : ℝ) :
    Waves (sin θ) (cosine n θ φ) (sine n θ φ) := by
  constructor <;> funext i <;> rw [C_apply]
  · have hp := (shift angle φ i 1).1
    have hm := (shift angle φ i (-1)).1
    simp only [Int.cast_one, Int.cast_neg, ← sub_eq_add_neg, one_mul, neg_mul] at hp hm
    rw [hp, hm]
    simp only [cos_add, cos_sub, Pi.smul_apply, smul_eq_mul, sine]
    ring
  · have hp := (shift angle φ i 1).2
    have hm := (shift angle φ i (-1)).2
    simp only [Int.cast_one, Int.cast_neg, ← sub_eq_add_neg, one_mul, neg_mul] at hp hm
    rw [hp, hm]
    simp only [sin_add, sin_sub, Pi.smul_apply, smul_eq_mul, cosine]
    ring

theorem Waves.squared (h : Waves s a b) :
    H n *ᵥ a = s ^ 2 • a ∧ H n *ᵥ b = s ^ 2 • b := by
  constructor <;>
    simp only [H, sq, neg_mulVec, ← mulVec_mulVec, h.1, h.2, mulVec_smul,
      neg_smul, mulVec_neg, smul_neg, neg_neg, mul_smul]

theorem even_eigen {t : ℝ} (h : H n *ᵥ a = t • a) (p : ℝ[X]) :
    even n p *ᵥ a = p.eval t • a := by
  have hp (k : ℕ) : (H n ^ k) *ᵥ a = t ^ k • a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, ← mul_smul, pow_succ']
  simp only [even, Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, sum_mulVec,
    smul_mulVec, hp, Finset.sum_smul, mul_smul]

theorem Waves.odd_action (h : Waves s a b) (p : ℝ[X]) :
    odd n p *ᵥ a = -(p.eval (s ^ 2) * s) • b ∧
    odd n p *ᵥ b = (p.eval (s ^ 2) * s) • a := by
  constructor <;> simp only [odd, ← mulVec_mulVec, even_eigen h.squared.1,
    even_eigen h.squared.2, mulVec_smul, h.1, h.2, mul_smul, neg_smul, smul_neg]

/-- Lift four real amplitudes to the original sites. -/
def mode (a b : ZMod n → ℝ) (x v y w : ℝ) (i : Site n) : ℝ :=
  match i.1.val with
  | 0 => x * a i.2
  | 1 => v * b i.2
  | 2 => y * a i.2
  | _ => w * b i.2

/-- Rephased storage symbol in the same field order as `Hall.pairing`. -/
def symbol (s : ℝ) (c u z f : ℝ[X]) (a b : ZMod n → ℝ) (x v y w : ℝ) : Site n → ℝ :=
  let c' := c.eval (s ^ 2) * s
  let f' := f.eval (s ^ 2) * s
  let u' := u.eval (s ^ 2)
  let z' := z.eval (s ^ 2)
  mode a b (6 / 5 * x + c' * v + u' * y) (6 / 5 * v + c' * x + z' * w)
    (6 / 5 * y + u' * x + f' * w) (6 / 5 * w + z' * v + f' * y)

theorem ambient_apply (c u z f : ℝ[X]) (X : Site n → ℝ) (r : Fin 4) (i : ZMod n) :
    (ambient n c u z f *ᵥ X) (r, i) =
      ∑ t, (blocks n c u z f r t *ᵥ (fun j => X (t, j))) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, ambient, of_apply]

theorem Waves.ambient_action (h : Waves s a b) (c u z f : ℝ[X]) (x v y w : ℝ) :
    ambient n c u z f *ᵥ mode a b x v y w = symbol s c u z f a b x v y w := by
  funext ⟨r, i⟩
  rw [ambient_apply, Fin.sum_univ_four]
  have fields :
      (fun j => mode a b x v y w (0, j)) = x • a ∧
      (fun j => mode a b x v y w (1, j)) = v • b ∧
      (fun j => mode a b x v y w (2, j)) = y • a ∧
      (fun j => mode a b x v y w (3, j)) = w • b := ⟨rfl, rfl, rfl, rfl⟩
  rw [fields.1, fields.2.1, fields.2.2.1, fields.2.2.2]
  fin_cases r <;>
    simp [blocks, mulVec_smul, smul_mulVec, neg_mulVec, even_eigen h.squared.1, even_eigen h.squared.2,
      (h.odd_action c).1, (h.odd_action c).2, (h.odd_action f).1, (h.odd_action f).2,
      symbol, mode] <;> ring

theorem fourier_action {q : ℤ} (angle : n * θ = (q : ℝ) * (2 * π))
    (φ : ℝ) (c u z f : ℝ[X]) (x v y w : ℝ) :
    ambient n c u z f *ᵥ mode (cosine n θ φ) (sine n θ φ) x v y w =
      symbol (sin θ) c u z f (cosine n θ φ) (sine n θ φ) x v y w :=
  (fourier_waves angle φ).ambient_action c u z f x v y w

def field (X : Site n → ℝ) (r : Fin 4) (i : ZMod n) : ℝ := X (r, i)

/-- The physical skew generator in the original site coordinates. -/
def generator (X : Site n → ℝ) (i : Site n) : ℝ :=
  match i.1.val with
  | 0 => (C n *ᵥ field X 1) i.2 - (H n *ᵥ field X 2) i.2
  | 1 => (C n *ᵥ field X 0) i.2
  | 2 => (C n *ᵥ field X 3) i.2 + (H n *ᵥ field X 0) i.2
  | _ => (C n *ᵥ field X 2) i.2

theorem Waves.generator_action (h : Waves s a b) (x v y w : ℝ) :
    generator (mode a b x v y w) =
      mode a b (s * v - s ^ 2 * y) (-s * x) (s ^ 2 * x + s * w) (-s * y) := by
  have hx : field (mode a b x v y w) 0 = x • a := rfl
  have hv : field (mode a b x v y w) 1 = v • b := rfl
  have hy : field (mode a b x v y w) 2 = y • a := rfl
  have hw : field (mode a b x v y w) 3 = w • b := rfl
  funext ⟨r, i⟩
  unfold generator
  rw [hx, hv, hy, hw]
  fin_cases r <;> simp [mode, mulVec_smul, h.1, h.2, h.squared.1] <;> ring

end
end Navier.Analysis.Hall.Stencil

/-- info: 'Navier.Analysis.Hall.Stencil.fourier_waves' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.fourier_waves

/-- info: 'Navier.Analysis.Hall.Stencil.Waves.squared' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.Waves.squared

/-- info: 'Navier.Analysis.Hall.Stencil.even_eigen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.even_eigen

/-- info: 'Navier.Analysis.Hall.Stencil.Waves.odd_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.Waves.odd_action

/-- info: 'Navier.Analysis.Hall.Stencil.ambient_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.ambient_apply

/-- info: 'Navier.Analysis.Hall.Stencil.Waves.ambient_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.Waves.ambient_action

/-- info: 'Navier.Analysis.Hall.Stencil.fourier_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.fourier_action

/-- info: 'Navier.Analysis.Hall.Stencil.Waves.generator_action' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Analysis.Hall.Stencil.Waves.generator_action
