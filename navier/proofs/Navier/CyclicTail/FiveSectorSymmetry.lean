import Navier.CyclicTail.FiveKey
import Navier.CyclicTail.SquareSymmetry

/-! Signed rotations preserve the corrected form, including the outgoing mass. -/

namespace Navier.CyclicTail.Lattice.Five

open scoped InnerProductSpace
open SquareSymmetry

set_option autoImplicit false

noncomputable section

variable (r : Fin 3) (e : Sector)

private def perm : Equiv.Perm Wave where
  toFun := mode r e
  invFun k i := sign (e i) * k (i + r)
  left_inv k := by
    funext i
    dsimp only
    rw [mode_coord]
    cases e i <;> simp [sign]
  right_inv k := by
    funext i
    obtain ⟨j, hj⟩ := (Equiv.addRight r).surjective i
    change j + r = i at hj
    subst i
    rw [mode_coord]
    dsimp only
    cases e j <;> simp [sign]

theorem outside_mode (N : ℕ) (k : Wave) :
    outsideCube N (mode r e k) ↔ outsideCube N k := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := (Equiv.addRight r).surjective i
    change j + r = i at hj
    subst i
    exact ⟨j, by rwa [mode_abs] at hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + r, by rwa [mode_abs]⟩

def carried (x y : Lattice) : Prop :=
  ∀ k, y (mode r e k) = phase e k • basis r e (x k)

theorem carried_inner {x y v w : Lattice} (h : carried r e x y) (g : carried r e v w) :
    ⟪y, w⟫_ℝ = ⟪x, v⟫_ℝ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (perm r e).tsum_eq]
  refine tsum_congr fun k => ?_
  change ⟪y (mode r e k), w (mode r e k)⟫_ℝ = _
  rw [h k, g k, real_inner_smul_left, real_inner_smul_right,
    LinearIsometryEquiv.inner_map_map]
  unfold phase
  split <;> simp

theorem carried_out {x y : Lattice} (h : carried r e x y) :
    carried r e (exterior 5 x) (exterior 5 y) := by
  intro k
  rw [exterior_apply, exterior_apply]
  have hv := outside_mode r e 5 k
  unfold outsideCube at hv
  simp only [hv, h k]
  split <;> simp

def twist (e : Sector) (u : Key) : ℝ := phase e u.1 * (sign (e u.2) : ℝ)

def moved (r : Fin 3) (e : Sector) (u : Key) : Key := (mode r e u.1, u.2 + r)

theorem carried_impulse (u : Key) :
    carried r e (impulse u) (twist e u • impulse (moved r e u)) := by
  intro k
  simp only [lp.coeFn_smul, Pi.smul_apply, impulse, moved]
  by_cases hk : k = u.1
  · rw [hk, lp.single_apply_self, lp.single_apply_self]
    ext i
    obtain ⟨j, hj⟩ := (Equiv.addRight r).surjective i
    change j + r = i at hj
    subst i
    simp only [twist, PiLp.smul_apply, smul_eq_mul, basis_coord, PiLp.single_apply,
      add_left_inj]
    by_cases hj : j = u.2 <;> simp [hj]
  · rw [lp.single_apply_ne _ _ _ ((mode_injective r e).ne hk), lp.single_apply_ne _ _ _ hk,
      map_zero, smul_zero, smul_zero]

theorem entry_scale (a b : ℝ) (x y : Lattice) :
    Direct.entry 5 q t (a • x) (b • y) = a * b * Direct.entry 5 q t x y := by
  simp only [Direct.entry, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem entry_moved (u v : Key) :
    twist e u * twist e v *
      Direct.entry 5 q t (impulse (moved r e u)) (impulse (moved r e v)) =
      Direct.entry 5 q t (impulse u) (impulse v) := by
  rw [← entry_scale]
  have h := carried_impulse r e u
  have g := carried_impulse r e v
  have h' := basis_drift r e _ _ h
  have g' := basis_drift r e _ _ g
  unfold Direct.entry
  rw [carried_inner r e h g, carried_inner r e h' g,
    carried_inner r e (carried_out r e h') (carried_out r e g')]

def rotate (r : Fin 3) := moved r (fun _ => true)

private theorem rotate_coord (u : Key) (i : Fin 3) : (rotate r u).1 (i + r) = u.1 i := by
  simp [rotate, moved, mode_coord, sign]

theorem rotate_injective : Function.Injective (rotate r) := by
  intro u v h
  exact Prod.ext (mode_injective r (fun _ => true) (congrArg Prod.fst h))
    (add_right_cancel (show u.2 + r = v.2 + r from congrArg Prod.snd h))

theorem rotate_valid {σ τ : Sector} (h : ∀ i, τ (i + r) = σ i) {u : Key}
    (hu : valid σ u) : valid τ (rotate r u) := by
  refine ⟨⟨?_, (outside_mode r (fun _ => true) 2 u.1).mpr hu.1.2.1,
    mt (outside_mode r (fun _ => true) 5 u.1).mp hu.1.2.2⟩, ?_⟩
  · intro i
    obtain ⟨j, hj⟩ := (Equiv.addRight r).surjective i
    change j + r = i at hj
    rw [← hj, rotate_coord]
    exact hu.1.1 j
  · intro i
    obtain ⟨j, hj⟩ := (Equiv.addRight r).surjective i
    change j + r = i at hj
    rw [← hj, rotate_coord, add_sub_right_comm, rotate_coord, h,
      show (rotate r u).2 = u.2 + r from rfl]
    simp only [add_left_inj]
    exact hu.2 j

private theorem rotate_coeff (u v : Key) : coeff (rotate r u) (rotate r v) = coeff u v := by
  have hm (x : Key) : mult (rotate r x).1 = mult x.1 := by
    unfold mult
    rw [← Equiv.prod_comp (Equiv.addRight r)]
    exact Finset.prod_congr rfl fun i _ => by rw [Equiv.coe_addRight, rotate_coord]
  unfold coeff
  rw [hm, hm]
  congr 1
  simpa only [rotate, twist, phase, mask, if_true, zero_mul, Finset.sum_const_zero, Int.zero_emod,
    sign, Int.cast_one, mul_one, one_mul] using entry_moved r (fun _ => true) u v

private theorem rotate_positive {σ τ : Sector} (h : ∀ i, τ (i + r) = σ i)
    (hp : Positive τ) : Positive σ := by
  classical
  intro S hs x
  let back := Function.invFun (rotate r)
  have hback : ∀ u, back (rotate r u) = u := Function.leftInverse_invFun (rotate_injective r)
  have hs' : ∀ u ∈ S.image (rotate r), valid τ u := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact rotate_valid r h (hs v hv)
  simpa only [Finset.sum_image (rotate_injective r).injOn, rotate_coeff, hback] using
    hp _ hs' (fun u => x (back u))

theorem has_representative (σ : Sector) :
    ∃ (r : Fin 3) (τ : Sector), representative τ ∧ ∀ i, τ (i + r) = σ i := by
  have h : ∀ s : Sector, ∃ (r : Fin 3) (t : Sector),
      (t = ![false, false, false] ∨ t = ![false, false, true] ∨
       t = ![false, true, true] ∨ t = ![true, true, true]) ∧ ∀ i, t (i + r) = s i := by
    decide
  exact h σ

theorem positive_all (h : ∀ σ, representative σ → Positive σ) (σ : Sector) :
    Positive σ := by
  obtain ⟨r, τ, hr, he⟩ := has_representative σ
  exact rotate_positive r he (h τ hr)

end
end Navier.CyclicTail.Lattice.Five
