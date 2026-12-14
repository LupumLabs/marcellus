import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!. Recover two independent directions from the actual four-dimensional box. -/

namespace Max.Arithmetic.FourLogProjection

set_option autoImplicit false

abbrev Box (q : ℕ) := Fin 4 → Fin q
abbrev Vector4 := Fin 4 → ℤ

def point {q : ℕ} (x : Box q) : Vector4 := fun i => (x i).val

variable {q : ℕ} {A : Type*} [DecidableEq A]

def images (q : ℕ) (π : Vector4 → A) : Finset A :=
  Finset.univ.image fun x : Box q => π (point x)

/-- Differences retain witnesses in the original box, even for affine fibers. -/
def FiberDifference (q : ℕ) (π : Vector4 → A) (u : Vector4) : Prop :=
  ∃ x y : Box q, π (point x) = π (point y) ∧ u = point x - point y

omit [DecidableEq A] in
theorem FiberDifference.short {π : Vector4 → A} {u : Vector4}
    (h : FiberDifference q π u) (i : Fin 4) : (u i).natAbs < q := by
  obtain ⟨x, y, _, rfl⟩ := h
  simp only [Pi.sub_apply, point]
  omega

private theorem slice_collision (π : Vector4 → A) (h : (images q π).card < q ^ 3)
    (i : Fin 4) : ∃ u, FiberDifference q π u ∧ u ≠ 0 ∧ u i = 0 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro he; simp [he] at h)
  let slice (x : Fin 3 → Fin q) : Box q :=
    i.insertNth (α := fun _ => Fin q) ⟨0, hq⟩ x
  let color (x : Fin 3 → Fin q) : ↥(images q π) :=
    ⟨π (point (slice x)), Finset.mem_image.mpr ⟨slice x, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨x, y, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt color (by simpa [Fintype.card_pi_const] using h)
  refine ⟨_, ⟨slice x, slice y, congrArg Subtype.val he, rfl⟩, ?_, ?_⟩
  · intro hz
    apply hne
    funext j
    have hj := congrFun (sub_eq_zero.mp hz) (i.succAbove j)
    simpa [point, slice, Fin.ext_iff] using hj
  · simp [point, slice]

/-- A nonzero coordinate minor witnesses independence over the rationals.
The second collision is forced in a slice transverse to the first one. -/
theorem independent_differences (π : Vector4 → A) (h : (images q π).card < q ^ 3) :
    ∃ u v, FiberDifference q π u ∧ FiberDifference q π v ∧
      ∃ i j, u i * v j - u j * v i ≠ 0 := by
  obtain ⟨u, hu, hne, _⟩ := slice_collision π h 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨v, hv, hvne, hvi⟩ := slice_collision π h i
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hvne
  exact ⟨u, v, hu, hv, i, j, by rw [hvi, mul_zero, sub_zero]; exact mul_ne_zero hi hj⟩


/-- The packing argument needs integral coordinates for actual differences,
and lower bounds along and off the first direction. Neither uniqueness of
coordinates nor a choice of basis in the dual lattice is used. -/
structure FiberDirections (q : ℕ) (π : Vector4 → A) (μ ν : ℕ) where
  u : Vector4
  w : Vector4
  along : ∃ i, μ ≤ (u i).natAbs
  transverse : ∀ a b : ℤ, b ≠ 0 → ∃ i, ν ≤ (a * u i + b * w i).natAbs
  cover : ∀ v, FiberDifference q π v → ∃ a b : ℤ, ∀ i, v i = a * u i + b * w i

variable {π : Vector4 → A} {μ ν : ℕ}

theorem second_lt_of_small_image (D : FiberDirections q π μ ν)
    (h : (images q π).card < q ^ 3) : ν < q := by
  obtain ⟨u, v, hu, hv, i, j, hij⟩ := independent_differences π h
  have along (z) (hz : FiberDifference q π z) (hν : q ≤ ν) :
      ∃ a : ℤ, ∀ i, z i = a * D.u i := by
    obtain ⟨a, b, hab⟩ := D.cover z hz
    by_cases hb : b = 0
    · exact ⟨a, by simpa [hb] using hab⟩
    obtain ⟨k, hk⟩ := D.transverse a b hb
    rw [← hab] at hk
    exact False.elim ((hz.short k).not_ge (hν.trans hk))
  by_contra! hν
  obtain ⟨a, ha⟩ := along u hu hν
  obtain ⟨b, hb⟩ := along v hv hν
  apply hij
  rw [ha, ha, hb, hb]
  ring

omit [DecidableEq A] in
private lemma separated (D : FiberDirections q π μ ν) {m k : ℕ}
    (hν : q ≤ m * ν) (hμ : q ≤ m * k * μ) (x y : Box q) (a b : ℤ)
    (he : ∀ i, point x i - point y i =
      (m : ℤ) * k * a * D.u i + (m : ℤ) * b * D.w i) : x = y := by
  have small (i) : (point x i - point y i).natAbs < q := by unfold point; omega
  have hb : b = 0 := by
    by_contra hb
    obtain ⟨i, hi⟩ := D.transverse (k * a) b hb
    apply (small i).not_ge
    rw [he, show (m : ℤ) * k * a * D.u i + (m : ℤ) * b * D.w i =
      m * (k * a * D.u i + b * D.w i) by ring, Int.natAbs_mul, Int.natAbs_natCast]
    exact hν.trans (Nat.mul_le_mul_left m hi)
  subst b
  simp only [mul_zero, zero_mul, add_zero] at he
  have ha : a = 0 := by
    by_contra ha
    obtain ⟨i, hi⟩ := D.along
    apply (small i).not_ge
    rw [he, mul_assoc _ a, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_natCast, Int.natAbs_natCast]
    exact hμ.trans (Nat.mul_le_mul_left _ (hi.trans
      (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ha))))
  funext i
  have hi := he i
  simp only [ha, mul_zero, zero_mul, point] at hi
  omega

private lemma packing (D : FiberDirections q π μ ν) {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k) (hν : q ≤ m * ν) (hμ : q ≤ m * k * μ) :
    q ^ 4 ≤ (images q π).card * (m * k * m) := by
  let color (x : Box q) : ↥(images q π) :=
    ⟨π (point x), Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have rep (t : ↥(images q π)) : ∃ y : Box q, π (point y) = t.val := by
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp t.property
    exact ⟨y, hy⟩
  choose base hbase using rep
  choose a b hab using fun x : Box q => D.cover (point x - point (base (color x)))
    ⟨x, base (color x), (hbase (color x)).symm, rfl⟩
  let code (x : Box q) := (color x, (a x : ZMod (m * k)), (b x : ZMod m))
  have hinj : Function.Injective code := by
    intro x y h
    obtain ⟨hc, ha, hb⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    obtain ⟨r, hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ha.symm
    obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hb.symm
    rw [Nat.cast_mul] at hr
    apply separated D hν hμ x y r s
    intro i
    have hx := hab x i
    have hy := hab y i
    rw [hc] at hx
    simp only [Pi.sub_apply] at hx hy
    rw [← hr, ← hs, show point x i - point y i =
      (point x i - point (base (color y)) i) - (point y i - point (base (color y)) i) by ring,
      hx, hy]
    ring
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero (m * k) := ⟨(Nat.mul_pos hm hk).ne'⟩
  simpa [Box, Fintype.card_pi_const, Fintype.card_prod, ZMod.card] using
    Fintype.card_le_of_injective code hinj

private lemma round_up {n : ℕ} (hn : 0 < n) (h : n ≤ 2 * q) :
    ∃ m : ℕ, 0 < m ∧ q ≤ m * n ∧ m * n ≤ 2 * q := by
  by_cases hq : q ≤ n
  · exact ⟨1, Nat.one_pos, by simpa, by simpa⟩
  refine ⟨q / n + 1, Nat.succ_pos _, ?_⟩
  rw [Nat.add_mul, one_mul, mul_comm (q / n)]
  have := Nat.div_add_mod q n
  have := Nat.mod_lt q hn
  omega

/-- The clipped product bound. The factor four pays for rounding each
residue period up to the next multiple. -/
theorem projection_bound (D : FiberDirections q π μ ν) (hμ : 0 < μ) (hle : μ ≤ ν) :
    q ^ 2 * min q μ * min q ν ≤ 4 * (images q π).card := by
  by_cases hq : q = 0
  · simp [hq]
  have hp := Nat.pos_of_ne_zero hq
  obtain ⟨m, hm, h₁, h₂⟩ := round_up (q := q) (n := min q ν) (by omega) (by omega)
  have h₃ := (Nat.mul_le_mul_left m (min_le_min_left q hle)).trans h₂
  obtain ⟨k, hk, h₄, h₅⟩ := round_up (q := q) (Nat.mul_pos hm (by omega : 0 < min q μ)) h₃
  rw [← mul_assoc, mul_comm k m] at h₄ h₅
  have hc := packing D hm hk (h₁.trans (Nat.mul_le_mul_left m (min_le_right _ _)))
    (h₄.trans (Nat.mul_le_mul_left _ (min_le_right _ _)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 2) hp)
  calc
    q ^ 2 * (q ^ 2 * min q μ * min q ν) = q ^ 4 * (min q μ * min q ν) := by ring
    _ ≤ (images q π).card * (m * k * m) * (min q μ * min q ν) := Nat.mul_le_mul_right _ hc
    _ = (images q π).card * (m * k * min q μ * (m * min q ν)) := by ring
    _ ≤ (images q π).card * (2 * q * (2 * q)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₅ h₂)
    _ = q ^ 2 * (4 * (images q π).card) := by ring

theorem product_bound (D : FiberDirections q π μ ν) (hμ : 0 < μ) (hle : μ ≤ ν)
    (h : (images q π).card < q ^ 3) :
    ν < q ∧ q ^ 2 * μ * ν ≤ 4 * (images q π).card := by
  have hν := second_lt_of_small_image D h
  exact ⟨hν, by simpa only [min_eq_right hν.le, min_eq_right (hle.trans hν.le)] using
    projection_bound D hμ hle⟩

end Max.Arithmetic.FourLogProjection
