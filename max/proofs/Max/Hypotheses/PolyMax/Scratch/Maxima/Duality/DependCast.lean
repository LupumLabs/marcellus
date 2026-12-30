import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependCheck
import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependIntegral

/-! # Exact interpretation of the integral moment equations

The five integer equations at each observation are equivalent to zero gradient
and Hessian −I, provided the squared-distance checks passed. Positive input
distances make both the source atoms and the common denominator nonsingular.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependCast

open Jet ConverseSigned DependCheck DependScale Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Point} {q r : Fin n → ℤ} {x z : Point} {t : ℤ}

def real (z : Point) : V := (z.1, z.2)

theorem sub (z x : Point) : real (z - x) = real z - real x := by
  simp [real]

theorem real_inj : Function.Injective real := by
  intro u v h
  simpa [real, Prod.ext_iff] using h

theorem integral_iff {u : V} : Integral u ↔ ∃ z : Point, real z = u := by
  rcases u with ⟨u,v⟩
  simp only [Integral, int_iff, real, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨⟨a,ha⟩,⟨b,hb⟩⟩ => ⟨a,b,ha,hb⟩, fun ⟨a,b,ha,hb⟩ => ⟨⟨a,ha⟩,⟨b,hb⟩⟩⟩

theorem area (z w : Point) : DependRays.area (real z) (real w) = (cross z w : ℝ) := by
  simp [real, DependRays.area, cross]

theorem length_iff :
    (0 < t ∧ t ^ 2 = rangeSq (z - x)) ↔
    real z ≠ real x ∧ radius (real z - real x) = (t : ℝ) := by
  have eq : radius (real z - real x) ^ 2 = (rangeSq (z - x) : ℝ) := by
    rw [← sub, radius_sq]
    simp only [rangeSq, real, Int.cast_add, Int.cast_pow]
  constructor
  · rintro ⟨ht,he⟩
    have hp : (0 : ℝ) < t := by exact_mod_cast ht
    have le : 0 ≤ radius (real z - real x) := Real.sqrt_nonneg _
    rw [← he, Int.cast_pow] at eq
    have h := (sq_eq_sq₀ le hp.le).mp eq
    refine ⟨fun e => hp.ne ?_, h⟩
    simpa [e, radius] using h
  rintro ⟨hne,he⟩
  have hp := radius_pos (sub_ne_zero.mpr hne)
  rw [he] at hp eq
  exact ⟨by exact_mod_cast hp, by exact_mod_cast eq⟩

def embed : Moments →+ Jet.One where
  toFun m := (real m.1, m.2.1, m.2.2.1, m.2.2.2)
  map_zero' := by simp [real]
  map_add' _ _ := by simp [real]

theorem embed_inj : Function.Injective embed := by
  intro a b h
  simpa [embed, real, Prod.ext_iff] using h

theorem whole (r : Fin n → ℤ) (i : Fin n) : r i ^ 5 * without r i = denominator r :=
  mul_prod_erase _ (fun j => r j ^ 5) (mem_univ i)

theorem denom_pos (h : distances p x r) : 0 < (denominator r : ℝ) := by
  have hp : 0 < denominator r := prod_pos (fun i _ => pow_pos (h i).1 _)
  exact_mod_cast hp

theorem scaled (h : distances p x r) (q : Fin n → ℤ) (i : Fin n) :
    embed (column (p i - x) (r i) (q i * without r i)) =
      (denominator r : ℝ) • ((q i : ℝ) • atom (real (p i) - real x)) := by
  have he := (length_iff.mp (h i)).2
  have hr : (0 : ℝ) < r i := by exact_mod_cast (h i).1
  rw [← whole r i]
  simp only [embed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, real, column, Prod.fst_sub,
    Prod.snd_sub, Int.cast_sub, Int.cast_mul, Int.cast_pow, atom] at he ⊢
  rw [he]
  ext <;> simp [outer, Prod.smul_mk] <;> field_simp

theorem equations_iff (h : distances p x r) :
    equations p q x r ↔ load (real ∘ p) (real x) (fun i => (q i : ℝ)) = roundJet := by
  have ne := (denom_pos h).ne'
  have goal : embed (target (denominator r)) = (denominator r : ℝ) • roundJet := by
    simp [embed, target, real, roundJet]
  rw [equations, ← embed_inj.eq_iff, map_sum, goal]
  simp only [scaled h, ← Finset.smul_sum]
  exact (smul_right_injective Jet.One ne).eq_iff

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DependCast
