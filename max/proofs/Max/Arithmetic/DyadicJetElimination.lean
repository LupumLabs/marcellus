import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!. Integral block elimination after the scalar Hankel reduction.
A pivot block has entries of depths 6, 1 and 2. A gap of thirteen
between scalar pivots leaves the next block in the same class. -/

namespace Max.Arithmetic.DyadicJetElimination

set_option autoImplicit false

noncomputable section

abbrev Pair (R : Type*) := R × R
abbrev Block (R : Type*) [CommRing R] := Module.End R (Pair R)

variable {R : Type*} [CommRing R]

/-- A lower triangular pivot with prescribed unit parts. -/
def Good (B : Block R) : Prop :=
  ∃ a b c : Rˣ, ∀ x, B x = (64 * a.val * x.1, 2 * c.val * x.1 + 4 * b.val * x.2)

def pairDiag (d : R) (x : Pair R) : Pair R := (2 * d * x.1, 128 * d * x.2)

private def upper (u : Rˣ) (v : R) : Pair R ≃ₗ[R] Pair R where
  toFun x := (u.val * x.1 + v * x.2, x.2)
  invFun x := (u⁻¹.val * (x.1 - v * x.2), x.2)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp; ring

theorem Good.diagonalize {B : Block R} (h : Good B) (d : R) :
    ∃ P Q : Pair R ≃ₗ[R] Pair R, ∀ x, d • B (Q x) = P (pairDiag d x) := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨(LinearEquiv.prodComm R R R).trans
    (upper (-(a * c⁻¹ * b)) (32 * a.val * c⁻¹.val)),
    upper c⁻¹ (-2 * c⁻¹.val * b.val), fun x => ?_⟩
  rw [h]
  ext <;> simp [upper, pairDiag]
  · ring
  · linear_combination (2 * d * x.1 - 4 * d * b.val * x.2) * c.val_inv

private theorem unit_sub (hu : ∀ x : R, IsUnit (1 + 2*x)) (u : Rˣ) (x : R) :
    IsUnit (u.val - 2*x) := by
  convert u.isUnit.mul (hu (-(u⁻¹.val * x))) using 1
  linear_combination (2*x) * u.val_inv

/-- The two integral shears use the same multiplier C. The Schur complement
at the next position is B' - C, still a valid pivot. -/
theorem Good.multiplier (hu : ∀ x : R, IsUnit (1 + 2*x))
    {B : Block R} (h : Good B) (e : R) :
    ∃ C : Block R, (∀ x, B (C x) = (8192 * e) • x) ∧
      (∀ x, C (B x) = (8192 * e) • x) ∧
      ∀ B' : Block R, Good B' → Good (B' - C) := by
  obtain ⟨a, b, c, h⟩ := h
  let C : Block R :=
    { toFun := fun x => (128 * e * a⁻¹.val * x.1,
        -64 * e * c.val * a⁻¹.val * b⁻¹.val * x.1 + 2048 * e * b⁻¹.val * x.2)
      map_add' := by intros; ext <;> simp <;> ring
      map_smul' := by intros; ext <;> simp <;> ring }
  refine ⟨C, fun x => ?_, fun x => ?_, ?_⟩
  · rw [h]
    ext <;> simp [C]
    · linear_combination (8192 * e * x.1) * a.val_inv
    · linear_combination (8192 * e * x.2 - 256 * e * c.val * a⁻¹.val * x.1) * b.val_inv
  · rw [h]
    ext <;> simp [C]
    · linear_combination (8192 * e * x.1) * a.val_inv
    · linear_combination (-4096 * e * c.val * b⁻¹.val * x.1) * a.val_inv +
        (8192 * e * x.2) * b.val_inv
  · rintro B' ⟨a', b', c', h'⟩
    obtain ⟨u, hu'⟩ := unit_sub hu a' (e * a⁻¹.val)
    obtain ⟨v, hv⟩ := unit_sub hu b' (256 * e * b⁻¹.val)
    obtain ⟨w, hw⟩ := unit_sub hu c' (-16 * e * c.val * a⁻¹.val * b⁻¹.val)
    refine ⟨u, v, w, fun x => ?_⟩
    rw [LinearMap.sub_apply, h']
    ext <;> simp [C, hu', hv, hw] <;> ring

abbrev Vectors (R : Type*) (n : ℕ) := Fin (n + 1) → Pair R

private def spike (n : ℕ) : Pair R →ₗ[R] Vectors R n :=
  LinearMap.single R (fun _ : Fin (n+1) => Pair R) 0

/-- Block tridiagonal action on n+1 pairs. The two neighbors of edge
i,i+1 carry the same scalar d(i+1). -/
def chain : (n : ℕ) → (ℕ → R) → (ℕ → Block R) → Vectors R n → Vectors R n
  | 0, d, B, x => fun i => d 0 • B 0 (x i)
  | n + 1, d, B, x =>
    Fin.cons (d 0 • B 0 (x 0) + d 1 • x (Fin.succ 0))
      (chain n (d ∘ Nat.succ) (B ∘ Nat.succ) (Fin.tail x) + spike n (d 1 • x 0))

def diagonal (n : ℕ) (d : ℕ → R) (x : Vectors R n) : Vectors R n :=
  fun i => pairDiag (d i.val) (x i)

private def split (n : ℕ) : Vectors R (n+1) ≃ₗ[R] Pair R × Vectors R n where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem split_chain (n : ℕ) (d : ℕ → R) (B : ℕ → Block R) (x : Pair R × Vectors R n) :
    split n (chain (n+1) d B ((split n).symm x)) =
      (d 0 • B 0 x.1 + d 1 • x.2 0,
        chain n (d ∘ Nat.succ) (B ∘ Nat.succ) x.2 + spike n (d 1 • x.1)) := by
  simp [split, chain]

private theorem split_diagonal (n : ℕ) (d : ℕ → R) (x : Vectors R (n+1)) :
    split n (diagonal (n+1) d x) =
      (pairDiag (d 0) (x 0), diagonal n (d ∘ Nat.succ) (Fin.tail x)) := rfl

private def adjust (B : ℕ → Block R) (C : Block R) : ℕ → Block R
  | 0 => B 0 - C
  | i+1 => B (i+1)

private theorem adjust_chain (n : ℕ) (d : ℕ → R) (B : ℕ → Block R) (C : Block R)
    (x : Vectors R n) :
    chain n d (adjust B C) x = chain n d B x - spike n (d 0 • C (x 0)) := by
  cases n with
  | zero =>
    funext i
    obtain rfl : i = 0 := Fin.ext (by omega)
    simp [chain, spike, adjust, smul_sub]
  | succ n =>
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [chain, Fin.cons_zero, adjust, LinearMap.sub_apply, smul_sub, Pi.sub_apply,
        spike, LinearMap.single_apply, Pi.single_eq_same]
      exact sub_add_eq_add_sub _ _ _
    | succ i =>
      have he : adjust B C ∘ Nat.succ = B ∘ Nat.succ := rfl
      simp only [chain, Fin.cons_succ, he, Pi.sub_apply, spike, LinearMap.single_apply,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i), sub_zero]

private def colShear (n : ℕ) (C : Block R) :
    (Pair R × Vectors R n) ≃ₗ[R] Pair R × Vectors R n where
  toFun p := (p.1 - C (p.2 0), p.2)
  invFun p := (p.1 + C (p.2 0), p.2)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp [add_sub_add_comm]
  map_smul' _ _ := by simp [smul_sub]

private def rowShear (n : ℕ) (C : Block R) :
    (Pair R × Vectors R n) ≃ₗ[R] Pair R × Vectors R n where
  toFun p := (p.1, p.2 + spike n (C p.1))
  invFun p := (p.1, p.2 - spike n (C p.1))
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp [add_add_add_comm]
  map_smul' _ _ := by simp [smul_add]

private theorem shear (n : ℕ) (d : ℕ → R) (B : ℕ → Block R) (C : Block R)
    (e : R) (he : d 1 = d 0 * (8192 * e))
    (h : ∀ x, B 0 (C x) = (8192 * e) • x) (h' : ∀ x, C (B 0 x) = (8192 * e) • x)
    (p : Pair R × Vectors R n) :
    split n (chain (n+1) d B ((split n).symm (colShear n C p))) =
      rowShear n C (d 0 • B 0 p.1, chain n (d ∘ Nat.succ) (adjust (B ∘ Nat.succ) C) p.2) := by
  rw [split_chain, adjust_chain]
  apply Prod.ext
  · change d 0 • B 0 (p.1 - C (p.2 0)) + d 1 • p.2 0 = d 0 • B 0 p.1
    rw [map_sub, smul_sub, h, ← mul_smul, ← he, sub_add_cancel]
  · change _ + spike n (d 1 • (p.1 - C (p.2 0))) =
      _ - spike n (d 1 • C (p.2 0)) + spike n (C (d 0 • B 0 p.1))
    rw [map_smul C, h', ← mul_smul, ← he, smul_sub, map_sub, sub_add_eq_add_sub, add_sub_assoc]
    rfl

/-- After any common denominator is cleared, integral row and column
operations give the diagonal 2d₀, 128d₀, 2d₁, 128d₁, ... . -/
theorem diagonalize (hu : ∀ x : R, IsUnit (1 + 2*x)) (n : ℕ)
    (d : ℕ → R) (B : ℕ → Block R) (hb : ∀ i ≤ n, Good (B i))
    (hd : ∀ i < n, d i * 8192 ∣ d (i+1)) :
    ∃ P Q : Vectors R n ≃ₗ[R] Vectors R n,
      ∀ x, chain n d B (Q x) = P (diagonal n d x) := by
  induction n generalizing d B with
  | zero =>
    obtain ⟨P, Q, h⟩ := (hb 0 le_rfl).diagonalize (d 0)
    refine ⟨LinearEquiv.piCongrRight fun _ => P, LinearEquiv.piCongrRight fun _ => Q, ?_⟩
    intro x
    funext i
    obtain rfl : i = 0 := Fin.ext (by omega)
    exact h (x 0)
  | succ n ih =>
    obtain ⟨e, he⟩ := hd 0 (Nat.zero_lt_succ _)
    rw [mul_assoc] at he
    obtain ⟨C, h, h', hadj⟩ := (hb 0 (Nat.zero_le _)).multiplier hu e
    have hb' : ∀ i ≤ n, Good (adjust (B ∘ Nat.succ) C i) := by
      rintro (_ | i) hi
      · exact hadj _ (hb 1 (by omega))
      · exact hb (i+2) (by omega)
    obtain ⟨P, Q, ht⟩ := ih (d ∘ Nat.succ) _ hb'
      (fun i hi => hd (i+1) (by omega))
    obtain ⟨p, q, hp⟩ := (hb 0 (Nat.zero_le _)).diagonalize (d 0)
    refine ⟨(((split n).trans (p.prodCongr P)).trans (rowShear n C)).trans (split n).symm,
      (((split n).trans (q.prodCongr Q)).trans (colShear n C)).trans (split n).symm, ?_⟩
    intro x
    apply (split n).injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      shear n d B C e he h h', LinearEquiv.prodCongr_apply, split_diagonal, hp, ht]
    rfl

/-- The block contributed by a diagonal entry of the conjugated t-action. -/
def pivot (u : R) : Block R where
  toFun x := (u * x.1, 2 * x.1 + (u + 4) * x.2)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

theorem pivot_good (hu : ∀ x : R, IsUnit (1 + 2*x)) {u : R} (h : 128 ∣ u - 64) :
    Good (pivot u) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨a, ha⟩ := hu z
  obtain ⟨b, hb⟩ := hu (8 + 16*z)
  refine ⟨a, b, 1, fun x => ?_⟩
  rw [sub_eq_iff_eq_add.mp hz]
  ext <;> simp [pivot, ha, hb] <;> ring

/-- The scalar calculation gives a fourteen-bit gap. Thirteen suffice. -/
theorem diagonalize_pivots (hu : ∀ x : R, IsUnit (1 + 2*x)) (n : ℕ)
    (d u : ℕ → R) (hb : ∀ i ≤ n, 128 ∣ u i - 64)
    (hd : ∀ i < n, d i * 2^14 ∣ d (i+1)) :
    ∃ P Q : Vectors R n ≃ₗ[R] Vectors R n,
      ∀ x, chain n d (pivot ∘ u) (Q x) = P (diagonal n d x) := by
  apply diagonalize hu _ _ _ (fun i hi => pivot_good hu (hb i hi))
  intro i hi
  exact Dvd.dvd.trans ⟨2, by ring⟩ (hd i hi)

/-- A twelve-bit gap can already destroy rank. -/
theorem twelve_obstruction (R : Type*) [CommRing R] [CharZero R] :
    let d : ℕ → R := fun i => 4096 ^ i
    ∃ x : Vectors R 1, x ≠ 0 ∧ chain 1 d (fun _ => pivot 64) x = 0 := by
  let x : Vectors R 1 := Fin.cons (-128, 64) (fun _ => (2, -1))
  refine ⟨x, fun h => ?_, ?_⟩
  · have hx : (-1 : R) = 0 := congrArg (fun y : Vectors R 1 => (y (Fin.succ 0)).2) h
    exact neg_ne_zero.mpr one_ne_zero hx
  · funext i
    cases i using Fin.cases with
    | zero => ext <;> simp [chain, x, pivot] <;> ring
    | succ i =>
      obtain rfl : i = 0 := Fin.ext (by omega)
      ext <;> simp [chain, x, pivot, spike] <;> ring

end
end Max.Arithmetic.DyadicJetElimination
