import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic

/-! # Recovering linear factors from a family of null projections

Write L(t) = a + 2tz + t²b and D(t) = z + tb. Differentiation inserts
one D in the moment equations. On a sphere through the origin, D² differs
from Lb by a fixed multiple of z. A second differentiation thus recovers
the b moment by induction. In the plane z = 0 one differentiation suffices.
-/

namespace Max.Hypotheses.PolyMax.Planar

open Complex Filter Topology Finset

set_option autoImplicit false
noncomputable section

structure Coordinates (ι : Type*) where
  a : ι → ℂ
  b : ι → ℂ
  z : ι → ℂ
  surface : (∀ i, z i = 0) ∨ ∃ r : ℂ, ∀ i, z i ^ 2 - a i * b i = r * z i

namespace Coordinates

variable {ι : Type*} (P : Coordinates ι)

def L (i : ι) (t : ℝ) := P.a i + 2 * (t : ℂ) * P.z i + (t : ℂ) ^ 2 * P.b i

private def D (i : ι) (t : ℝ) := P.z i + (t : ℂ) * P.b i

private theorem cast_deriv (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
  simpa using! ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)

private theorem dL (i : ι) (t : ℝ) : HasDerivAt (P.L i) (2 * P.D i t) t := by
  have h := cast_deriv t
  convert! ((((h.const_mul 2).mul_const (P.z i)).const_add (P.a i)).add
    ((h.fun_pow 2).mul_const (P.b i))) using 1
  unfold D
  norm_num
  ring

private theorem dD (i : ι) (t : ℝ) : HasDerivAt (P.D i) (P.b i) t := by
  simpa only [one_mul] using! ((cast_deriv t).mul_const (P.b i)).const_add (P.z i)

variable [Fintype ι] {P} {c : ι → ℂ} {d : ℕ}

def Vanish (P : Coordinates ι) (c : ι → ℂ) (d : ℕ) :=
  ∀ k ≤ d, ∀ t : ℝ, 0 < t → ∑ i, c i * P.L i t ^ k = 0

private theorem deriv_sum {F : ι → ℝ → ℂ} {t : ℝ} {g : ι → ℂ}
    (ht : 0 < t) (zero : ∀ s, 0 < s → ∑ i, F i s = 0)
    (h : ∀ i, HasDerivAt (F i) (g i) t) : ∑ i, g i = 0 :=
  (HasDerivAt.fun_sum (u := univ) (fun i _ => h i)).unique
    ((hasDerivAt_const t 0).congr_of_eventuallyEq ((lt_mem_nhds ht).mono zero))

private theorem first (h : P.Vanish c (d + 1)) (k : ℕ) (hk : k ≤ d)
    (t : ℝ) (ht : 0 < t) : ∑ i, c i * P.L i t ^ k * P.D i t = 0 := by
  have ne : (((k + 1 : ℕ) : ℂ) * 2) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) two_ne_zero
  apply (mul_eq_zero.mp _).resolve_left ne
  rw [mul_sum]
  refine deriv_sum (F := fun i s => c i * P.L i s ^ (k + 1)) ht
    (h _ (Nat.succ_le_succ hk)) ?_
  intro i
  convert! ((P.dL i t).fun_pow (k + 1)).const_mul (c i) using 1
  rw [Nat.add_sub_cancel]
  ring

private theorem second (h : P.Vanish c (d + 1)) (k : ℕ) (hk : k ≤ d)
    (t : ℝ) (ht : 0 < t) :
    ∑ i, (c i * P.b i * P.L i t ^ k +
      2 * (k : ℂ) * c i * P.L i t ^ (k - 1) * P.D i t ^ 2) = 0 := by
  refine deriv_sum (F := fun i s => c i * P.L i s ^ k * P.D i s) ht (first h k hk) ?_
  intro i
  convert! (((P.dL i t).fun_pow k).const_mul (c i)).fun_mul (P.dD i t) using 1
  ring

private theorem bz (h : P.Vanish c (d + 1)) (k : ℕ) (hk : k ≤ d) (t : ℝ) (ht : 0 < t) :
    (∑ i, c i * P.b i * P.L i t ^ k) = 0 ∧ (∑ i, c i * P.z i * P.L i t ^ k) = 0 := by
  have lin (m) (hm : m ≤ d) :
      (∑ i, c i * P.z i * P.L i t ^ m) + t * (∑ i, c i * P.b i * P.L i t ^ m) = 0 := by
    rw [mul_sum, ← sum_add_distrib, ← first h m hm t ht]
    apply sum_congr rfl
    intro i _
    unfold D
    ring
  induction k with
  | zero =>
    have hb : ∑ i, c i * P.b i * P.L i t ^ 0 = 0 := by simpa using second h 0 hk t ht
    exact ⟨hb, by simpa only [hb, mul_zero, add_zero] using lin 0 hk⟩
  | succ k ih =>
    have hb : ∑ i, c i * P.b i * P.L i t ^ (k + 1) = 0 := by
      rcases P.surface with plane | ⟨r, sphere⟩
      · have eq := lin (k+1) hk
        simp only [plane, mul_zero, zero_mul, sum_const_zero, zero_add] at eq
        exact (mul_eq_zero.mp eq).resolve_left (ofReal_ne_zero.mpr ht.ne')
      · have hz := (ih (by omega)).2
        let m := 2 * ((k + 1 : ℕ) : ℂ)
        have ne : 1 + m ≠ 0 := by
          unfold m
          exact_mod_cast (show 1 + 2 * (k + 1) ≠ 0 by omega)
        apply (mul_eq_zero.mp _).resolve_left ne
        have eq0 : m * r * (∑ i, c i * P.z i * P.L i t ^ k) = 0 := by rw [hz, mul_zero]
        refine (add_zero _).symm.trans ?_
        conv_lhs => rhs; rw [← eq0]
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← second h (k+1) hk t ht]
        apply sum_congr rfl
        intro i _
        have eq : P.D i t ^ 2 = P.L i t * P.b i + r * P.z i := by
          rw [← sphere i]
          unfold L D
          ring
        rw [eq, Nat.add_sub_cancel, pow_succ (P.L i t)]
        unfold m
        ring
    exact ⟨hb, by simpa only [hb, mul_zero, add_zero] using lin (k+1) hk⟩

theorem Vanish.affine (h : P.Vanish c (d + 1)) (A B Z C : ℂ) :
    P.Vanish (fun i => c i * (A * P.a i + B * P.b i + Z * P.z i + C)) d := by
  intro k hk t ht
  obtain ⟨hb, hz⟩ := bz h k hk t ht
  have hc := h k (by omega) t ht
  have hl := h (k + 1) (by omega) t ht
  calc
    _ = A * (∑ i, c i * P.L i t ^ (k+1)) +
        (B - A * (t : ℂ)^2) * (∑ i, c i * P.b i * P.L i t ^ k) +
        (Z - 2*A*t) * (∑ i, c i * P.z i * P.L i t ^ k) +
        C * (∑ i, c i * P.L i t ^ k) := by
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      unfold L
      ring
    _ = 0 := by rw [hb, hz, hc, hl]; ring

end Coordinates
end
end Max.Hypotheses.PolyMax.Planar
