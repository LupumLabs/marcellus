import Max.Arithmetic.DyadicPencilProfile
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!. An integral proof of the weighted coefficient lower bound.
There are at most max(p,q) distinct nonconstant column labels after taking
forward differences. Repeated labels have determinant zero *before* any
multilinear expansion of the coupled columns. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation

open Module Submodule Matrix Polynomial DyadicBlock

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {h : ℤ}

abbrev PolySpace (n : ℕ) := Index n → ℤ[X]

def embed (v : Space n) : PolySpace n := fun i => C (v i)

def pair (a b : lattice n h) : PolySpace n := embed a.val + (X : ℤ[X]) • embed b.val

def baseRows (n : ℕ) (h : ℤ) : Set (PolySpace n) :=
  {w | ∃ v : lattice n h, reduce n h v = 0 ∧ embed v.val = w}

def width (n : ℕ) (h : ℤ) := max (p n h) (q n h)

def label (n : ℕ) (h : ℤ) (i : Fin (width n h)) : PolySpace n :=
  pair ((step n h 0 ^ i.val) (generator n h 1 0))
    ((step n h 0 ^ i.val) (generator n h 2 0))

def family (n : ℕ) (h : ℤ) : Submodule ℤ[X] (PolySpace n) :=
  span ℤ[X] (baseRows n h ∪ Set.range (label n h))

def cost (n : ℕ) (h : ℤ) : ℕ := finrank Binary (Q n h) - width n h

theorem cost_eq (n : ℕ) (h : ℤ) : cost n h = min (simplified n h) (coupled n h) := by
  have he := endpoint_max _ _ _ ⟨_, kill_alpha n h⟩ ⟨_, kill_beta n h⟩
  have ha := simplified_add n h
  have hb := coupled_add n h
  unfold cost width p q
  unfold p at ha
  omega

private theorem integral_minor {T : Set (Index n)} [Fintype T]
    (ht : Fintype.card T ≤ width n h) (v : Index n → lattice n h)
    (hv : ∀ i, i ∉ T → reduce n h (v i) = 0) :
    (2 : ℤ) ^ cost n h * (ambientIndex n h : ℤ) ∣ (Matrix.of fun i => (v i).val).det := by
  let f := fun i : T => reduce n h (v i)
  let P := span Binary (Set.range f)
  have hp : finrank Binary P ≤ width n h := (finrank_range_le_card f).trans ht
  have hh := P.finrank_quotient_add_finrank
  have hl : cost n h ≤ finrank Binary (Q n h ⧸ P) := by unfold cost; omega
  apply (index_iff (preimage n h P) _).mp
  · rw [preimage_index, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_dvd_mul (pow_dvd_pow _ hl) dvd_rfl
  intro i
  refine ⟨v i, ?_, rfl⟩
  change reduce n h (v i) ∈ P
  by_cases hi : i ∈ T
  · exact subset_span ⟨⟨i,hi⟩, rfl⟩
  · rw [hv i hi]
    exact zero_mem _

/-- A nonzero minor uses at most one row for each label. This counts rows
before replacing a paired row by either of its two integral summands. -/
theorem family_minor (A : Matrix (Index n) (Index n) ℤ[X]) (ha : ∀ i, A i ∈ family n h) :
    C ((2 : ℤ) ^ cost n h * (ambientIndex n h : ℤ)) ∣ A.det := by
  classical
  apply det_span _ (fun _ => baseRows n h ∪ Set.range (label n h)) _ A ha
  intro B hb
  by_cases hz : B.det = 0
  · rw [hz]; exact dvd_zero _
  let T : Set (Index n) := {i | B i ∉ baseRows n h}
  have ht : Fintype.card T ≤ width n h := by
    choose g hg using fun i : T => (hb i).resolve_left i.property
    have hi : Function.Injective g := by
      intro i j he
      apply Subtype.ext
      by_contra hn
      exact hz (det_zero_of_row_eq hn ((hg i).symm.trans ((congrArg _ he).trans (hg j))))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hi
  let F := fun i => {w | ∃ v : lattice n h, embed v.val = w ∧ (i ∉ T → reduce n h v = 0)}
  refine det_span _ F ?_ B ?_
  · intro M hm
    change ∀ i, ∃ v : lattice n h, embed v.val = M i ∧ (i ∉ T → reduce n h v = 0) at hm
    choose v he hv using hm
    have hd := _root_.map_dvd (C : ℤ →+* ℤ[X]) (integral_minor (T := T) ht v hv)
    rw [RingHom.map_det] at hd
    have eq : (C : ℤ →+* ℤ[X]).mapMatrix (Matrix.of fun i => (v i).val) = M :=
      Matrix.ext fun i j => congrFun (he i) j
    rwa [eq] at hd
  intro i
  by_cases hi : i ∈ T
  · obtain ⟨j, hj⟩ := (hb i).resolve_left hi
    rw [← hj]
    apply Submodule.add_mem
    · exact subset_span ⟨_, rfl, fun hn => (hn hi).elim⟩
    · exact Submodule.smul_mem _ (X : ℤ[X]) (subset_span ⟨_, rfl, fun hn => (hn hi).elim⟩)
  · have hx : B i ∈ baseRows n h := by simpa [T] using hi
    obtain ⟨v,hv,he⟩ := hx
    exact subset_span ⟨v, he, fun _ => hv⟩

private theorem base_mem (v : lattice n h) (hv : reduce n h v = 0) :
    embed v.val ∈ family n h := subset_span (.inl ⟨v, hv, rfl⟩)

private theorem add_pair (a b c d : lattice n h) :
    pair (a + c) (b + d) = pair a b + pair c d := by
  funext i
  simp only [pair, embed, Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
  ring

private theorem step_next (u : Fin 3) (i x : ℕ) :
    (step n h 0 ^ i) (generator n h u (x+1)) =
      (step n h 0 ^ (i+1)) (generator n h u x) + (step n h 0 ^ i) (generator n h u x) := by
  rw [pow_succ, End.mul_apply, ← map_add]
  simp [step, shift_generator]

/-- At the last level both entries reduce to zero. Descending the difference
table recovers every coupled column without ever splitting a label. -/
theorem pair_mem (n : ℕ) (h : ℤ) (x : ℕ) :
    pair (generator n h 1 x) (generator n h 2 x) ∈ family n h := by
  suffices ∀ i ≤ width n h, ∀ x,
      pair ((step n h 0 ^ i) (generator n h 1 x)) ((step n h 0 ^ i) (generator n h 2 x))
        ∈ family n h by simpa using this 0 (Nat.zero_le _) x
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro x
    have ha : (delta n h ^ width n h) (alpha n h) = 0 :=
      (length_le_iff _ _ ⟨_, kill_alpha n h⟩ _).mp (le_max_left _ _)
    have hb : (delta n h ^ width n h) (beta n h) = 0 :=
      (length_le_iff _ _ ⟨_, kill_beta n h⟩ _).mp (le_max_right _ _)
    apply Submodule.add_mem
    · apply base_mem
      rw [step_pow_reduce]
      apply kill_orbit _ _ ha
      rw [linear_space]
      exact subset_span (Set.mem_range_self _)
    · apply Submodule.smul_mem
      apply base_mem
      rw [step_pow_reduce]
      apply kill_orbit _ _ hb
      rw [quadratic_space]
      exact subset_span (Set.mem_range_self _)
  | of_succ i hi ih =>
    intro x
    induction x with
    | zero => exact subset_span (.inr ⟨⟨i, hi⟩, rfl⟩)
    | succ x hx =>
      rw [step_next, step_next, add_pair]
      exact (family n h).add_mem (ih _) hx

/-- The original grid, with the perturbation replaced by hX. -/
def scaledPoint (n : ℕ) (h : ℤ) (p : ℕ × ℕ) : PolySpace n :=
  fun i => C ((p.1 : ℤ) ^ i.1.val) * (C ((9 : ℤ) ^ p.1) * (1 + C h * X) ^ p.2) ^ i.2.val

private theorem quotient_poly (hh : (2 : ℤ) ∣ h) (z : ℕ) :
    ∃ y w : ℤ[X], (1 + C h * X) ^ z = 1 + C h * y ∧ y * (y - X) = 2 * w := by
  have hy : ∃ r : ℤ[X], (1 + C h * X) ^ z = 1 + C h * (C (z : ℤ) * X + 2 * r) := by
    obtain ⟨a, rfl⟩ := hh
    induction z with
    | zero => exact ⟨0, by simp⟩
    | succ z ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨r + C a * X * (C (z : ℤ) * X + 2 * r), ?_⟩
      rw [pow_succ, hr]
      push_cast
      simp only [map_add, map_one, map_mul, map_ofNat]
      ring
  obtain ⟨r, hr⟩ := hy
  obtain ⟨c, hc⟩ := Int.two_dvd_mul_add_one ((z : ℤ) - 1)
  rw [sub_add_cancel] at hc
  have he := congrArg (C : ℤ →+* ℤ[X]) hc
  simp only [map_sub, map_one, map_mul, map_ofNat] at he
  refine ⟨_, C c * X^2 + r * ((2*C (z : ℤ)-1) * X + 2*r), hr, ?_⟩
  linear_combination X^2 * he

theorem scaled_mem (n : ℕ) (hh : (2 : ℤ) ∣ h) (x z : ℕ) :
    scaledPoint n h (x,z) ∈ family n h := by
  obtain ⟨y,w,hy,hw⟩ := quotient_poly hh z
  have he : scaledPoint n h (x,z) = embed (column n h 0 x) +
      y • pair (generator n h 1 x) (generator n h 2 x) +
      w • embed (column n h 2 x + column n h 2 x) := by
    funext ⟨i,j⟩
    simp only [scaledPoint, hy, pair, embed, generator, column, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_pow]
    rw [← pow_mul (C (9 : ℤ)) j.val, Nat.mul_comm j.val, pow_mul]
    fin_cases j <;> simp (config := { decide := true }) [weight]
    · ring
    · linear_combination ((x : ℤ[X]) ^ i.val * ((9 : ℤ[X]) ^ x) ^ 2 * (h : ℤ[X]) ^ 2) * hw
  rw [he]
  have hx : embed (column n h 0 x) ∈ family n h :=
    base_mem (generator n h 0 x) (residue_zero n h x)
  have hb := base_mem (generator n h 2 x + generator n h 2 x) (by rw [map_add, double_zero])
  exact (family n h).add_mem ((family n h).add_mem hx ((family n h).smul_mem y (pair_mem _ _ _)))
    ((family n h).smul_mem w hb)

end
end Max.Arithmetic.DyadicPencil.Evaluation
