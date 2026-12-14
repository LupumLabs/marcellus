import Mhd.Bridges.RankOneKypMomentRows

/-! Same-speed mixtures against arbitrary real test directions. -/

namespace Mhd.RankOneKypMomentCover.Mixture

open RankOneKypMomentRigidity Continuation Moments Matrix
open Mhd.Certificates.PositiveDefinite

/-- Common denominator of the pivot, speed and transverse coordinates. -/
def D : ℤ := 237818400000

noncomputable def speed : ℝ := 503 / 500

structure Atom where
  τ : ℤ
  u : ℤ
  X : ℤ
  Y : ℤ
  Z : ℤ
  P : ℤ
  B : ℤ
  H : ℤ
  K : ℤ

namespace Atom

variable (q : Atom)

noncomputable def t : ℝ := q.τ / (D : ℝ)

noncomputable def point : Point ℝ :=
  ⟨q.X / (q.u : ℝ), q.Y / (q.u : ℝ), q.Z / (q.u : ℝ), q.P / (q.u : ℝ),
    q.B / (q.u : ℝ), q.H / (q.u : ℝ), q.K / (q.u : ℝ)⟩

noncomputable def scale : ℝ := (D : ℝ) * q.u

noncomputable def value (r : Dual.Test) : ℝ :=
  q.scale ^ 2 * r.eval (pointMass q.point) (pivot ceiling speed) speed q.t

def first : ℤ :=
  (D^2 - q.τ^2)*q.Z*q.P - D*q.X*(D*(q.X+q.K)+q.τ*(q.Y+q.H))

def second : ℤ :=
  D*q.Y*(D*(q.Y+q.H)+q.τ*(q.X+q.K)) - (D^2 - q.τ^2)*q.Z*q.B

def pencil : Dual.PencilId → Pencil ℤ :=
  let w := 229268907503 * q.u
  let l (r : ℤ) := block (4*r*(q.Z-q.P)-D*q.u) (2*r*q.H) (7*(D/5)*q.u-4*r*q.B)
    (D*q.Z) (-D*q.Y) w
  let b (r : ℤ) := block (4*r*q.P-D*q.u) (2*r*q.K) (7*(D/5)*q.u-4*r*(q.Z-q.B))
    (q.τ*q.Z) (-D*q.Y) w
  fun a => match a with
  | .lower14 => l D
  | .lower23 => b D
  | .upper14 => l 239245310400
  | .upper23 => b 239245310400

private theorem pivot_eq : pivot ceiling speed = 229268907503 / (D : ℝ) := by
  norm_num [pivot, ceiling, speed, D, RankOneKypCostSaturation.coefficient]

theorem first_eq (h : q.u ≠ 0) : (q.first : ℝ) = q.value .minusG₁ := by
  have hu : (q.u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  simp only [first, value, scale, Dual.Test.eval, g₁, Real.inner_apply, pointMass, point, t,
    smul_eq_mul]
  push_cast
  unfold D
  push_cast
  field_simp
  ring

theorem second_eq (h : q.u ≠ 0) : (q.second : ℝ) = q.value .g₂ := by
  have hu : (q.u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  simp only [second, value, scale, Dual.Test.eval, g₂, Real.inner_apply, pointMass, point, t,
    smul_eq_mul]
  push_cast
  unfold D
  push_cast
  field_simp

theorem pencil_eq (h : q.u ≠ 0) (a : Dual.PencilId) (i j : Fin 3) :
    (q.pencil a i j : ℝ) =
      q.scale * a.eval (pointMass q.point) (pivot ceiling speed) speed q.t i j := by
  have hu : (q.u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  have castBlock (a b c d e f : ℤ) (a' b' c' d' e' f' : ℝ)
      (ha : a = q.scale * a') (hb : b = q.scale * b') (hc : c = q.scale * c')
      (hd : d = q.scale * d') (he : e = q.scale * e') (hf : f = q.scale * f') :
      ((block a b c d e f i j : ℤ) : ℝ) = q.scale * block a' b' c' d' e' f' i j := by
    fin_cases i <;> fin_cases j <;>
      first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf
  rw [pivot_eq]
  cases a <;> simp only [pencil, Dual.PencilId.eval, L14, L23, pointMass, smul_eq_mul] <;>
    apply castBlock <;> norm_num [point, scale, speed, D, t] <;> field_simp <;> ring

theorem pencil_symm (a : Dual.PencilId) (i j : Fin 3) :
    q.pencil a i j = q.pencil a j i := by
  cases a <;> fin_cases i <;> fin_cases j <;> rfl

end Atom

abbrev square (n : ℕ) := Fin n → Fin n → ℤ

def pair (a b : Dual.PencilId) (q : Atom) (i j : Fin 9) : ℤ :=
  let k := (@finProdFinEquiv 3 3).symm i
  let l := (@finProdFinEquiv 3 3).symm j
  q.pencil a k.1 l.1 * q.pencil b k.2 l.2

def y (a : Dual.PencilId) (q : Atom) (i j : Fin 3) : ℤ :=
  D * q.Y * q.pencil a i j

variable {n : ℕ}

private theorem quad_eq {ι : Type*} [Fintype ι] (e : Fin n ≃ ι) (A : square n)
    (M : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ)
    (hs : ∀ i j, A i j = A j i)
    (he : ∀ i j, (A i j : ℝ) = c * M (e i) (e j)) :
    quad A (v ∘ e) = c * (star v ⬝ᵥ M *ᵥ v) := by
  simp only [quad, Function.comp_apply, mulVec, dotProduct, Pi.star_apply, star_trivial,
    Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  have h : A (min i j) (max i j) = A i j := by
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, hs]
  rw [h, he]
  ring

private theorem pair_eq (a b : Dual.PencilId) (q : Atom) (h : q.u ≠ 0)
    (v : Fin 3 × Fin 3 → ℝ) :
    quad (pair a b q) (v ∘ (@finProdFinEquiv 3 3).symm) =
      q.scale ^ 2 * (star v ⬝ᵥ tensor
        (a.eval (pointMass q.point) (pivot ceiling speed) speed q.t)
        (b.eval (pointMass q.point) (pivot ceiling speed) speed q.t) *ᵥ v) := by
  apply quad_eq
  · intro i j
    simp only [pair]
    rw [q.pencil_symm a, q.pencil_symm b]
  · intro i j
    simp only [pair, Int.cast_mul, q.pencil_eq h, tensor, of_apply, Real.inner_apply]
    ring

private theorem y_eq (a : Dual.PencilId) (q : Atom) (h : q.u ≠ 0) (v : Fin 3 → ℝ) :
    quad (y a q) v = q.value (.y a v) := by
  simp only [Atom.value, Dual.Test.eval]
  apply quad_eq (Equiv.refl _) _ _ _ v
  · intro i j
    rw [y, y, q.pencil_symm]
  · intro i j
    have hy : (D : ℝ) * q.Y = q.scale * (pointMass q.point).Y := by
      have hu : (q.u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
      simp only [pointMass, Atom.point, Atom.scale]
      field_simp
    simp only [y, Int.cast_mul, q.pencil_eq h, withY, of_apply, Real.inner_apply,
      Equiv.refl_apply, hy]
    ring

def aggregate (qs : List Atom) (f : Atom → square n) (i j : Fin n) : ℤ :=
  (qs.map fun q => f q i j).sum

private theorem quad_aggregate (qs : List Atom) (f : Atom → square n) (v : Fin n → ℝ) :
    quad (aggregate qs f) v = (qs.map fun q => quad (f q) v).sum := by
  induction qs with
  | nil => simp [quad, aggregate]
  | cons q qs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [quad, aggregate, List.map_cons, List.sum_cons, Int.cast_add, add_mul,
      Finset.sum_add_distrib]

def shift (m : ℤ) (A : square n) (i j : Fin n) := A i j - if i = j then m else 0

private theorem shift_le {m : ℤ} {A : square n} (h : check (shift m A) = true)
    (v : Fin n → ℝ) : (m : ℝ) * (∑ i, v i ^ 2) ≤ quad A v := by
  have hm (i j : Fin n) : min i j = max i j ↔ i = j := by
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, eq_comm]
  have hq := quad_nonneg h v
  simp only [quad, shift, hm, Int.cast_sub, apply_ite Int.cast, Int.cast_zero, sub_mul,
    ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at hq
  simpa only [quad, sq, Finset.mul_sum, mul_assoc] using sub_nonneg.mp hq

def mass (q : Atom) : ℤ :=
  D^2 * (q.u^2 + q.X^2 + q.Y^2 + q.Z^2 + q.P^2 + q.B^2 + q.H^2 + q.K^2)

/-- The margin is measured before division by total mass. -/
structure Verified (qs : List Atom) (m : ℤ) : Prop where
  valid : ∀ q ∈ qs, q.u ≠ 0
  first : m ≤ (qs.map Atom.first).sum
  second : m ≤ (qs.map Atom.second).sum
  self (a : Dual.PencilId) : check (shift m (aggregate qs (pair a a))) = true
  mixed : check (shift m (aggregate qs (pair .lower14 .lower23))) = true
  y (a : Dual.PencilId) : check (shift m (aggregate qs (Mixture.y a))) = true

noncomputable def weight : Dual.Test → ℝ
  | .minusG₁ | .g₂ => 1
  | .self _ v | .mixed v => ∑ i, v i ^ 2
  | .y _ v => ∑ i, v i ^ 2

variable {qs : List Atom} {m : ℤ}

private theorem aggregate_le {f : Atom → square n} {v : Fin n → ℝ} {r : Dual.Test}
    (h : Verified qs m) (hc : check (shift m (aggregate qs f)) = true)
    (he : ∀ q, q.u ≠ 0 → quad (f q) v = q.value r) :
    (m : ℝ) * (∑ i, v i ^ 2) ≤ (qs.map fun q => q.value r).sum := by
  rw [← List.map_congr_left (l := qs) (f := fun q => quad (f q) v)
    (g := fun q => q.value r) (fun q hq => he q (h.valid q hq)), ← quad_aggregate]
  exact shift_le hc v

theorem Verified.bound (h : Verified qs m) (r : Dual.Test) :
    (m : ℝ) * weight r ≤ (qs.map fun q => q.value r).sum := by
  have scalar (f : Atom → ℤ) (hs : m ≤ (qs.map f).sum) (r : Dual.Test)
      (he : ∀ q : Atom, q.u ≠ 0 → (f q : ℝ) = q.value r) :
      (m : ℝ) ≤ (qs.map fun q => q.value r).sum := by
    have hi : (m : ℝ) ≤ ((qs.map f).sum : ℤ) := Int.cast_le.mpr hs
    rw [Int.cast_list_sum, List.map_map] at hi
    rwa [List.map_congr_left (l := qs) (f := Int.cast ∘ f)
      (g := fun q => q.value r) (fun q hq => he q (h.valid q hq))] at hi
  have reindex (v : Fin 3 × Fin 3 → ℝ) :
      (∑ i, v i ^ 2) = ∑ i, (v ∘ (@finProdFinEquiv 3 3).symm) i ^ 2 :=
    (Fintype.sum_equiv (@finProdFinEquiv 3 3).symm _ _ fun _ => rfl).symm
  cases r with
  | minusG₁ => rw [weight, mul_one]; exact scalar _ h.first _ Atom.first_eq
  | g₂ => rw [weight, mul_one]; exact scalar _ h.second _ Atom.second_eq
  | self a v =>
    rw [weight, reindex]
    exact aggregate_le h (h.self a) fun q hq => pair_eq a a q hq v
  | mixed v =>
    rw [weight, reindex]
    exact aggregate_le h h.mixed fun q hq => pair_eq _ _ q hq v
  | y a v => exact aggregate_le h (h.y a) fun q hq => y_eq a q hq v

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {tests : ι → Dual.Test}

private theorem sum_swap (f : Atom → ι → ℝ) :
    (qs.map fun q => ∑ i, f q i).sum = ∑ i, (qs.map fun q => f q i).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem Verified.weighted (h : Verified qs m) (hw : ∀ i, 0 ≤ w i) :
    (m : ℝ) * (∑ i, w i * weight (tests i)) ≤
      (qs.map fun q => q.scale ^ 2 *
        Dual.sum w tests (pointMass q.point) (pivot ceiling speed) speed q.t).sum := by
  simp only [Dual.sum, Finset.mul_sum, sum_swap]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mul_left_comm (m : ℝ) (w i), mul_left_comm (_ ^ 2 : ℝ) (w i),
    List.sum_map_mul_left]
  exact mul_le_mul_of_nonneg_left (h.bound _) (hw i)

private theorem mass_eq (q : Atom) (h : q.u ≠ 0) :
    (mass q : ℝ) = q.scale ^ 2 * sizeSq q.point := by
  have hu : (q.u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  simp only [mass, Atom.scale, sizeSq, Atom.point]
  push_cast
  field_simp
  ring

private theorem exists_le_of_sum_le {f g : Atom → ℝ} (hne : qs ≠ [])
    (hs : (qs.map f).sum ≤ (qs.map g).sum) : ∃ q ∈ qs, f q ≤ g q := by
  by_contra! h
  have ht : (qs.map g).sum < (qs.map f).sum := by
    clear hs
    induction qs with
    | nil => contradiction
    | cons q qs ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      refine add_lt_add_of_lt_of_le (h q (by simp)) ?_
      by_cases hq : qs = []
      · simp [hq]
      exact (ih hq fun p hp => h p (List.mem_cons_of_mem _ hp)).le
  exact ht.not_ge hs

/-- A finite nonnegative combination fails to separate at one of the sampled points.
The same coefficients and directions must be used at every node. -/
theorem Verified.obstruction (h : Verified qs m) (hne : qs ≠ []) {δ : ℝ}
    (hm : (m : ℝ) = δ * (qs.map mass).sum) (hw : ∀ i, 0 ≤ w i) (tests : ι → Dual.Test) :
    ∃ q ∈ qs, δ * sizeSq q.point * (∑ i, w i * weight (tests i)) ≤
      Dual.sum w tests (pointMass q.point) (pivot ceiling speed) speed q.t := by
  have hb := h.weighted (tests := tests) hw
  rw [hm, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left,
    ← List.sum_map_mul_right] at hb
  obtain ⟨q, hq, he⟩ := exists_le_of_sum_le hne hb
  have hu : (q.u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (h.valid q hq)
  refine ⟨q, hq, le_of_mul_le_mul_left ?_ (sq_pos_of_ne_zero
    (show q.scale ≠ 0 from mul_ne_zero (by norm_num [D]) hu))⟩
  simp only [Function.comp_apply, mass_eq q (h.valid q hq)] at he
  exact le_trans (le_of_eq (by ring)) he

end Mhd.RankOneKypMomentCover.Mixture
