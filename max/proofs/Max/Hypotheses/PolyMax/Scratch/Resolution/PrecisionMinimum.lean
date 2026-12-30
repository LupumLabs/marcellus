import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimum
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCrowd

/-! # A common terminal scale and a contraction on the late components

Choose one integer maximizer of least bit height h among the all-sign
regular, nonneutral candidates. At depth ⌈log₂ h⌉ + 7n + 38 the actual
component labels separate every root on each signing. At k doublings
before the end, for k ≤ n, at most 2^k roots still share their label
with another root. Thus an array with more than 2^(2k) roots has fewer
than the square root of its population still in crowded components at
that level. This does not bound the number of labels already separated
before the late tail.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.PrecisionMinimum

open HeightMinimum HeightCrowd LiftInteger BranchCount Electrostatics Conditioned Set

set_option autoImplicit false
noncomputable section

variable {n k : ℕ} [NeZero n] {q : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ}

def depth (n : ℕ) [NeZero n] := HeightMinimum.scale n + 7*n + 38

theorem upper (n : ℕ) [NeZero n] :
    depth n ≤ 60*n^2 + 8*n*Nat.clog 2 n + 87*n + 54 := by
  have := HeightMinimum.upper n
  unfold HeightExponent.power at this
  unfold depth
  omega

theorem quadratic (n : ℕ) [NeZero n] : depth n ≤ 209 * n^2 := by
  have le := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (@Nat.lt_two_pow_self n).le
  exact (upper n).trans (by nlinarith [NeZero.pos n, Nat.mul_le_mul_left n le])

theorem separated (c : Candidate q a (bits n)) (s : Sheet.Signs n) :
    InjOn (connectedComponentIn (smallField (sites a) (Sheet.charges (charges q) s)
      (Component.tau (depth n)))) (roots (sites a) (Sheet.charges (charges q) s)) := by
  obtain ⟨H, live, reg⟩ := signed c s
  have endpt := terminal H (bounded n) live reg (j := depth n) le_rfl
  unfold charges
  rw [← PrecisionSigns.cast]
  exact endpt

theorem tail (c : Candidate q a (bits n)) (s : Sheet.Signs n) (small : k ≤ n) :
    let r := Sheet.charges (charges q) s
    let j := depth n - k
    (crowded (sites a) r j).encard ≤ (2:ℕ∞)^k ∧
    (roots (sites a) r).encard ≤
      (Component.family (sites a) (roots (sites a) r) r j).encard + (2:ℕ∞)^k := by
  obtain ⟨H, live, reg⟩ := signed c s
  have low : n + 8 ≤ depth n - k := by unfold depth; omega
  have cap := HeightCrowd.tail H (bounded n) live reg (fine low) (k := k)
    (by unfold depth; omega)
  have le := count (HeightFloor.active live) (sites a) (depth n - k)
  unfold charges
  rw [← PrecisionSigns.cast]
  exact ⟨cap, le.trans (add_le_add_right cap _)⟩

theorem contraction (c : Candidate q a (bits n)) (s : Sheet.Signs n) (small : k ≤ n)
    (many : (2:ℕ∞)^(2*k) < (roots (sites a) (Sheet.charges (charges q) s)).encard) :
    (crowded (sites a) (Sheet.charges (charges q) s) (depth n - k)).encard ^ 2 <
      (roots (sites a) (Sheet.charges (charges q) s)).encard := by
  rw [mul_comm, pow_mul] at many
  exact lt_of_le_of_lt (pow_le_pow_left₀ bot_le (tail c s small).1 _) many

theorem maximum (n : ℕ) [NeZero n] :
    ∃ (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ), Candidate q a (bits n) ∧
      ∀ s, InjOn (connectedComponentIn (smallField (sites a) (Sheet.charges (charges q) s)
        (Component.tau (depth n)))) (roots (sites a) (Sheet.charges (charges q) s)) := by
  obtain ⟨q, a, c⟩ := minimum n
  exact ⟨q, a, c, separated c⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.PrecisionMinimum
