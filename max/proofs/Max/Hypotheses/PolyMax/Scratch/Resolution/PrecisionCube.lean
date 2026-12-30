import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimum
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightCubeCrowd

/-! # Precision on one integer maximizer, shared by every signing

Write h for the least bit height among candidates and B for
⌈log₂ h⌉ + 4⌈log₂ n⌉ + 34. At level B+t the entire cube has at most
2^(n−t) roots sharing their component with a different root on the
same sheet. A sheet with many unresolved roots may still exist,
but a collection of at least 2^(n−u) such sheets, each with at least
2^r unresolved roots at level j, must have j+r ≤ B+u.
At level B+n all component labels on each sheet are injective.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.PrecisionCube

open HeightMinimum HeightCubeCrowd LiftInteger Electrostatics BranchCount Conditioned Set
open Challenge Chamber

set_option autoImplicit false
noncomputable section

variable {n b j k r u : ℕ} [NeZero n] {q : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ}

def base (n : ℕ) [NeZero n] := HeightMinimum.scale n + 4 * Nat.clog 2 n + 34

def depth (n : ℕ) [NeZero n] := base n + n

theorem price (n : ℕ) [NeZero n] :
    depth n = HeightMinimum.scale n + HeightCube.scale n + 2 := by
  unfold depth base HeightCube.scale
  omega

theorem upper (n : ℕ) [NeZero n] :
    depth n ≤ 60*n^2 + 8*n*Nat.clog 2 n + 81*n + 4*Nat.clog 2 n + 50 := by
  have := HeightMinimum.upper n
  unfold HeightExponent.power at this
  unfold depth base
  omega

theorem quadratic (n : ℕ) [NeZero n] : depth n ≤ 203 * n^2 := by
  have le := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (@Nat.lt_two_pow_self n).le
  exact (upper n).trans (by nlinarith [NeZero.pos n, Nat.mul_le_mul_left n le])

theorem live (c : Candidate q a b) : ∃ i, q i ≠ 0 := by
  have nz : (q 0 : ℝ) ≠ 0 := c.regular.good.active 0
  exact ⟨0, Int.cast_ne_zero.mp nz⟩

omit [NeZero n] in
theorem regular (c : Candidate q a b) : HeightCubeCrowd.Regular a q := by
  intro s
  have h : Good (Height.parameters (sites a) (Sheet.charges (charges q) s)) := c.regular s
  exact h.regular

theorem tail (c : Candidate q a (bits n)) (fine : Nat.clog 2 n + 8 ≤ j)
    (late : depth n ≤ k+j) : population a q j ≤ (2:ℕ∞)^k :=
  HeightCubeCrowd.tail c.toData (bounded n) (live c) (regular c) fine
    ((price n).symm.trans_le late)

theorem decay (c : Candidate q a (bits n)) (le : k ≤ n) :
    population a q (base n + k) ≤ (2:ℕ∞)^(n-k) :=
  tail c (by unfold base; omega) (by unfold depth; omega)

theorem separated (c : Candidate q a (bits n)) (s : Sheet.Signs n) :
    InjOn (connectedComponentIn (smallField (sites a) (Sheet.charges (charges q) s)
      (Component.tau (depth n)))) (roots (sites a) (Sheet.charges (charges q) s)) := by
  apply HeightCrowd.separate
  apply (sheet s).trans
  simpa [depth] using decay c (le_refl n)

theorem share (c : Candidate q a (bits n)) (fine : Nat.clog 2 n + 8 ≤ j)
    (S : Finset (Sheet.Signs n)) (many : 2^(n-u) ≤ S.card)
    (high : ∀ s ∈ S, (2:ℕ∞)^r ≤
      (HeightCrowd.crowded (sites a) (Sheet.charges (charges q) s) j).encard) :
    j+r ≤ base n+u := by
  have low : (2:ℕ∞)^(n-u+r) ≤ population a q j := by
    have size : (2:ℕ∞)^(n-u) ≤ S.card := by exact_mod_cast many
    simp only [population, pow_add]
    refine (mul_le_mul_left size _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum high).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => bot_le))
  have cost := budget c.toData (live c) (regular c) (HeightCubeCrowd.fine fine)
  have cap : bits n * 2 ^ (HeightCube.scale n + 2) ≤ 2 ^ depth n := by
    rw [price, add_assoc, pow_add 2 (HeightMinimum.scale n)]
    exact Nat.mul_le_mul_right _ (bounded n)
  have cmp := (mul_le_mul_left low _).trans (cost.trans (Nat.cast_le.mpr cap))
  rw [← pow_add] at cmp
  have cmp' : (2:ℕ)^(n-u+r+j) ≤ 2 ^ depth n := by exact_mod_cast cmp
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp cmp'
  unfold depth at h
  omega

theorem maximum (n : ℕ) [NeZero n] :
    ∃ (q : Fin n → ℤ) (a : Fin n → Fin 3 → ℤ), Candidate q a (bits n) ∧
      ∀ s, InjOn (connectedComponentIn (smallField (sites a) (Sheet.charges (charges q) s)
        (Component.tau (depth n)))) (roots (sites a) (Sheet.charges (charges q) s)) := by
  obtain ⟨q,a,c⟩ := minimum n
  exact ⟨q,a,c,separated c⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.PrecisionCube
