import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentLattice
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimum

/-! # A half exponent outside the flat locus

For active distinct nonneutral integer arrays bounded by 2^h with
h ≥ n, the regular roots where 2^L times the operator norm exceeds
twice the unsigned slope number at most
2^(⌈(n+3L)/2⌉ + ⌈log₂ h⌉ + 3⌈log₂ n⌉ + 84) when 3L ≤ n.
This gives 2^(n/2+o(n)) if both L and log h are o(n).
The current general bound on the least witness height does not
ensure this. Flat roots are left out of the estimate.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRate

open Electrostatics LiftInteger BranchSpectrum SplitScale HeightMinimum Set

set_option autoImplicit false
noncomputable section

variable {n L h : ℕ} [NeZero n] {a : Fin n → Fin 3 → ℤ} {q : Fin n → ℤ}
  {T : Finset Space} {S : Set Space}

def width (n h L : ℕ) := Nat.clog 2 n + Nat.clog 2 h + 3*L + 76

def price (n h L : ℕ) := (n+3*L+1)/2 + Nat.clog 2 h + 3*Nat.clog 2 n + 84

omit [NeZero n] in
theorem cells (pos : 0 < h) (L : ℕ) :
    n * (4*h+6) * 2^(3*(L+1+23)) ≤ 2^width n h L := by
  have many : 4*h+6 ≤ 2^(Nat.clog 2 h+4) := by
    rw [pow_add]
    have le := Nat.le_pow_clog (by decide : 1 < 2) h
    omega
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.le_pow_clog (by decide : 1 < 2) n) many)).trans_eq ?_
  rw [← pow_add,← pow_add]
  congr 1
  unfold width
  omega

theorem count (H : HeightData.Data a q h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges q i ≠ 0) (nz : (∑ i, charges q i) ≠ 0)
    (reg : ∀ x ∈ T, Nondegenerate (sites a) (charges q) x)
    (strong : ∀ x ∈ T, ¬ Flat (sites a) (charges q) x L)
    (cost : 3*L ≤ n) : T.card ≤ 2^price n h L := by
  let r := (n+3*L+1)/2 + Nat.clog 2 h + Nat.clog 2 n + 38
  have pay : n + Nat.clog 2 h + width n h L ≤ 2*r+0 := by unfold r width; omega
  have live : ∃ i, q i ≠ 0 := ⟨0,Int.cast_ne_zero.mp (all 0)⟩
  have bound := HeightMomentShell.bands H live reg strong (δ := ((2:ℝ)^(h+1))⁻¹)
    (by positivity) (fun x hx => HeightMomentLattice.bands H inj all nz (reg x hx).1)
    (cells H.positive L) (by decide) pay
  have coeff : 18*n+87 ≤ 2^(Nat.clog 2 n+7) := by
    rw [pow_add]
    have le := Nat.le_pow_clog (by decide : 1 < 2) n
    have := NeZero.pos n
    omega
  let k := (n+3*L+1)/2 + Nat.clog 2 h + 3*Nat.clog 2 n + 83
  have left : (18*n+87)*2^width n h L ≤ 2^k := by
    apply (Nat.mul_le_mul_right _ coeff).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold width k; omega)
  have right : 2^(r+2*Nat.clog 2 n+17) ≤ 2^k :=
    Nat.pow_le_pow_right (by decide) (by unfold r k; omega)
  refine (bound.trans (Nat.add_le_add left right)).trans_eq ?_
  rw [← mul_two,← pow_succ]
  rfl

theorem encard (H : HeightData.Data a q h) (inj : Function.Injective (sites a))
    (all : ∀ i, charges q i ≠ 0) (nz : (∑ i, charges q i) ≠ 0)
    (reg : ∀ x ∈ S, Nondegenerate (sites a) (charges q) x)
    (strong : ∀ x ∈ S, ¬ Flat (sites a) (charges q) x L)
    (cost : 3*L ≤ n) : S.encard ≤ 2^price n h L := by
  have fin := HeightTail.finite reg
  rw [fin.encard_eq_coe_toFinset_card,← Nat.cast_ofNat (n := 2),← Nat.cast_pow,ENat.coe_le_coe]
  exact count H inj all nz (fun x hx => reg x (fin.mem_toFinset.mp hx))
    (fun x hx => strong x (fin.mem_toFinset.mp hx)) cost

def flatRoots (a : Fin n → Fin 3 → ℤ) (q : Fin n → ℤ) (L : ℕ) :=
  {x | Equilibrium (sites a) (charges q) x ∧ Flat (sites a) (charges q) x L}

theorem split (data : Candidate q a h) (cost : 3*L ≤ n) :
    Challenge.maxCount n ≤ 2^price n h L + (flatRoots a q L).encard := by
  let S := {x | Equilibrium (sites a) (charges q) x ∧ ¬ Flat (sites a) (charges q) x L}
  have good := data.regular.good
  have bd := encard (S := S) data.toData good.injective good.active good.mass
    (fun x hx => good.regular _ hx.1) (fun _ hx => hx.2) cost
  rw [← data.initial]
  apply le_trans _ (add_le_add_left bd _)
  apply le_trans _ (encard_union_le S (flatRoots a q L))
  apply encard_mono
  intro x hx
  exact (em (Flat (sites a) (charges q) x L)).elim
    (fun yes => .inr ⟨hx,yes⟩) (fun no => .inl ⟨hx,no⟩)

/-- The same least-height maximizing sample works at every threshold. -/
theorem maximum (n : ℕ) [NeZero n] :
    ∃ q a, Candidate (n := n) q a (bits n) ∧ ∀ L, 3*L ≤ n →
      Challenge.maxCount n ≤ 2^price n (bits n) L + (flatRoots a q L).encard := by
  obtain ⟨q,a,h⟩ := minimum n
  exact ⟨q,a,h,fun _ cost => split h cost⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentRate
