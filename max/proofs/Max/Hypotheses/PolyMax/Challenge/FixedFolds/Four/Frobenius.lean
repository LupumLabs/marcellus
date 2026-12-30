import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Nat.Prime.Basic
import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Digit

/-! # Injectivity of the four-coefficient encoding -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

namespace Digit

variable {K : Type} [Field K] [CharP K 97] {ζ : K}

private theorem two_ne : (2:K) ≠ 0 := by
  intro h
  have n : ((2 : ℕ) : K) = 0 := by simpa
  exact (by decide : ¬ 97 ∣ 2) ((CharP.cast_eq_zero_iff K 97 2).mp n)

private theorem nz (h : ζ^4 = 5) : ζ ≠ 0 := by
  intro eq
  rw [eq,zero_pow (by decide : 4 ≠ 0)] at h
  exact (by decide : ¬ 97 ∣ 5) ((CharP.cast_eq_zero_iff K 97 5).mp (by simpa using h.symm))

private theorem frob [Fact (Nat.Prime 97)] (h : ζ^4 = 5) :
    frobenius K 97 ζ = 22 * ζ := by
  rw [frobenius_def,show 97 = 4*24+1 from rfl,pow_succ,pow_mul,h]
  have eq := cast_mod (K := K) (5^24)
  norm_num at eq
  rw [eq]
  norm_num

private theorem square [Fact (Nat.Prime 97)] (h : ζ^4 = 5) :
    frobenius K 97 (ζ^2) = -ζ^2 := by
  rw [map_pow,frob h,mul_pow]
  linear_combination 5 * ζ^2 * (n97 (K := K))

private theorem pair [Fact (Nat.Prime 97)] (h : ζ^4 = 5) {a b : K}
    (fa : frobenius K 97 a = a) (fb : frobenius K 97 b = b)
    (eq : a + b*ζ^2 = 0) : a = 0 ∧ b = 0 := by
  have g := congrArg (frobenius K 97) eq
  rw [map_add,fa,map_mul,fb,square h,map_zero] at g
  constructor
  · apply mul_left_cancel₀ (two_ne (K := K))
    linear_combination eq + g
  apply mul_left_cancel₀ (mul_ne_zero (two_ne (K := K)) (pow_ne_zero 2 (nz h)))
  linear_combination eq - g

private theorem four [Fact (Nat.Prime 97)] (h : ζ^4 = 5) {a b c d : K}
    (fa : frobenius K 97 a = a) (fb : frobenius K 97 b = b)
    (fc : frobenius K 97 c = c) (fd : frobenius K 97 d = d)
    (eq : a + c*ζ^2 + (b+d*ζ^2)*ζ = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have twice : frobenius K 97 (frobenius K 97 ζ) = -ζ := by
    rw [frob h,map_mul,map_ofNat,frob h]
    linear_combination 5 * ζ * (n97 (K := K))
  let τ := (frobenius K 97).comp (frobenius K 97)
  have g := congrArg τ eq
  have t : τ ζ = -ζ := twice
  simp only [map_add,map_mul,map_pow,t,map_zero,neg_sq] at g
  simp only [τ,RingHom.comp_apply,fa,fb,fc,fd] at g
  obtain ⟨ea,ec⟩ := pair h fa fc (by
    apply mul_left_cancel₀ (two_ne (K := K))
    linear_combination eq+g)
  obtain ⟨eb,ed⟩ := pair h fb fd (by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne (K := K)) (nz h))
    linear_combination eq-g)
  exact ⟨ea,eb,ec,ed⟩

def different (x y : Digit) : Bool :=
  x.a%97 != y.a%97 || x.b%97 != y.b%97 || x.c%97 != y.c%97 || x.d%97 != y.d%97

theorem different_sound (h : ζ^4 = 5) {x y : Digit} (diff : different x y) :
    val ζ x ≠ val ζ y := by
  letI : Fact (Nat.Prime 97) := ⟨by decide⟩
  intro eq
  unfold val at eq
  have fix (a b : ℕ) : frobenius K 97 ((a:K) - b) = (a:K) - b := by simp
  obtain ⟨a,b,c,d⟩ := four h (fix x.a y.a) (fix x.b y.b) (fix x.c y.c) (fix x.d y.d)
    (by linear_combination eq)
  simp only [sub_eq_zero,CharP.cast_eq_iff_mod_eq K 97] at a b c d
  simp [different,a,b,c,d] at diff

end Digit

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
