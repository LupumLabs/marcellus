import Max.Hypotheses.Electrostatics.OddSphereMoments
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Complex.Module

/-! # A linear lower bound for signed harmonic rules

A complex null projection gives a harmonic product with one factor per
distinct site. We work in the real Cartesian polynomial space by carrying
the real part after multiplication by an arbitrary complex scalar.
-/

namespace Max.Hypotheses.Electrostatics.TwoShell

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace HarmonicSupport

open Fischer

private def raise (i : Fin 3) : Poly →ₗ[ℝ] Poly :=
  times.flip (![X 1 0 0, X 0 1 0, X 0 0 1] i)

private theorem raise_X (i : Fin 3) (a b c : ℕ) :
    raise i (X a b c) = ![X (a + 1) b c, X a (b + 1) c, X a b (c + 1)] i := by
  fin_cases i <;> simp [raise, times_X, Matrix.cons_val_two]

private theorem single (a b c : ℕ) (r : ℝ) :
    Finsupp.single (a, b, c) r = r • X a b c := by
  simp [X]

private theorem degree_raise (i : Fin 3) {f : Poly} {n : ℕ} (hf : DegreeLE f n) :
    DegreeLE (raise i f) (n + 1) := by
  induction f using Finsupp.induction with
  | zero => simp [DegreeLE]
  | single_add e r f he hr ih =>
    unfold DegreeLE at hf
    rw [Finsupp.support_single_add he hr] at hf
    obtain ⟨a, b, c⟩ := e
    have h : a + b + c ≤ n := hf _ (mem_cons_self _ _)
    rw [map_add, single, map_smul, raise_X]
    refine DegreeLE.add (DegreeLE.smul _ ?_) (ih fun d hd => hf d (mem_cons_of_mem hd))
    fin_cases i <;> exact degree_X (by omega)

private theorem eval_raise (i : Fin 3) (x : Point) (f : Poly) :
    eval x (raise i f) = x i * eval x f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hf hg => simp [hf, hg, mul_add]
  | single e r =>
    obtain ⟨a, b, c⟩ := e
    rw [single, map_smul, map_smul, map_smul, raise_X]
    fin_cases i <;> simp [eval_X, monomial, pow_succ, Matrix.cons_val_two] <;> ring

private theorem deriv_raise (i j : Fin 3) (f : Poly) :
    deriv j (raise i f) = raise i (deriv j f) + if i = j then f else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hf hg => simp only [map_add, hf, hg]; split <;> abel
  | single e r =>
    obtain ⟨a, b, c⟩ := e
    have shift (k : ℕ) (F : ℕ → Poly) :
        (k : ℝ) • F (k - 1 + 1) = (k : ℝ) • F k := by
      cases k <;> simp
    rw [single]
    fin_cases i <;> fin_cases j <;>
      simp [raise_X, deriv_X, Matrix.cons_val_two, add_smul]
    · rw [shift a (fun k => X k b c)]
    · rw [shift b (fun k => X a k c)]
    · rw [shift c (fun k => X a b k)]

private theorem laplacian_eq (f : Poly) :
    laplacian f = ∑ j, deriv j (deriv j f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hf hg => simp [hf, hg, sum_add_distrib]
  | single e r =>
    obtain ⟨a, b, c⟩ := e
    simp only [single, Fin.sum_univ_three, map_smul, ← smul_add]
    congr 1
    simp [laplacian_X, laplaceMono, second, deriv_X, Matrix.cons_val_two,
      smul_smul, Nat.sub_sub]

private abbrev Family := ℂ →ₗ[ℝ] Poly

private def project (ζ : Fin 3 → ℂ) (x : Point) : ℂ := ∑ j, (x j : ℂ) * ζ j

/-- Multiply by the affine factor with projected root `z`. -/
private def factor (ζ : Fin 3 → ℂ) (z : ℂ) (P : Family) : Family :=
  (∑ i, (raise i).comp (P.comp (LinearMap.mul ℝ ℂ (ζ i)))) -
    P.comp (LinearMap.mul ℝ ℂ z)

variable {ζ : Fin 3 → ℂ} {P Q : Family}

private theorem factor_apply (z c : ℂ) :
    factor ζ z P c = (∑ i, raise i (P (ζ i * c))) - P (z * c) := by
  simp [factor, LinearMap.sum_apply]

private theorem degree_factor {n : ℕ} (hd : ∀ c, DegreeLE (P c) n) (z c : ℂ) :
    DegreeLE (factor ζ z P c) (n + 1) := by
  rw [factor_apply, sub_eq_add_neg, ← neg_one_smul ℝ, Fin.sum_univ_three]
  exact (((degree_raise _ (hd _)).add (degree_raise _ (hd _))).add
    (degree_raise _ (hd _))).add (DegreeLE.smul _ fun e he => Nat.le_succ_of_le (hd _ e he))

private theorem eval_factor (x : Point) {u : ℂ}
    (he : ∀ c, eval x (P c) = (u * c).re) (z c : ℂ) :
    eval x (factor ζ z P c) = ((project ζ x - z) * u * c).re := by
  simp [factor_apply, eval_raise, he, project, Fin.sum_univ_three]
  ring

/-- The chain rule along the projection, with `Q` representing the first derivative. -/
private def Chain (ζ : Fin 3 → ℂ) (P Q : Family) : Prop :=
  ∀ i c, deriv i (P c) = Q (ζ i * c)

private theorem Chain.factor (h : Chain ζ P Q) (z : ℂ) :
    Chain ζ (factor ζ z P) (P + factor ζ z Q) := by
  intro j c
  unfold Chain at h
  simp only [factor_apply, map_sub, map_sum, deriv_raise, h, sum_add_distrib,
    sum_ite_eq', mem_univ, if_true, LinearMap.add_apply]
  simp only [mul_left_comm (ζ j)]
  abel

private theorem harmonic {R : Family} (null : ∑ j, ζ j ^ 2 = 0)
    (hp : Chain ζ P Q) (hq : Chain ζ Q R) (c : ℂ) : laplacian (P c) = 0 := by
  unfold Chain at hp hq
  simp only [laplacian_eq, hp, hq, ← mul_assoc, ← sq, ← map_sum, ← sum_mul, null,
    zero_mul, map_zero]

private theorem product (null : ∑ j, ζ j ^ 2 = 0) (s : Finset Point) (c : ℂ) :
    ∃ f : Poly, DegreeLE f s.card ∧ laplacian f = 0 ∧
      ∀ x, eval x f = ((∏ y ∈ s, (project ζ x - project ζ y)) * c).re := by
  suffices ∃ P Q R : Family, Chain ζ P Q ∧ Chain ζ Q R ∧
      (∀ c, DegreeLE (P c) s.card) ∧
      ∀ x c, eval x (P c) = ((∏ y ∈ s, (project ζ x - project ζ y)) * c).re by
    obtain ⟨P, Q, R, hp, hq, hd, he⟩ := this
    exact ⟨P c, hd c, harmonic null hp hq c, fun x => he x c⟩
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Complex.reLm.smulRight (X 0 0 0), 0, 0, ?_, ?_, ?_, ?_⟩
    · intro i c
      fin_cases i <;> simp [deriv_X, Matrix.cons_val_two]
    · intro i c
      simp
    · intro c
      exact DegreeLE.smul _ (degree_X (by decide))
    · simp [eval_X, monomial]
  | @insert y s hy ih =>
    obtain ⟨P, Q, R, hp, hq, hd, he⟩ := ih
    let z := project ζ y
    refine ⟨factor ζ z P, P + factor ζ z Q, Q + (Q + factor ζ z R), hp.factor z,
      ?_, ?_, ?_⟩
    · intro i c
      rw [LinearMap.add_apply, map_add, hp, hq.factor z]
      rfl
    · rw [card_insert_of_notMem hy]
      exact degree_factor hd z
    · intro x c
      rw [prod_insert hy]
      exact eval_factor x (he x) z c

/-- For `ζ = (1,t,i√(1+t²))` each nonzero site excludes at most one real slope. -/
private theorem avoiding (s : Finset Point) (hs : 0 ∉ s) :
    ∃ ζ : Fin 3 → ℂ, (∑ j, ζ j ^ 2) = 0 ∧ ∀ x ∈ s, project ζ x ≠ 0 := by
  obtain ⟨t, ht⟩ := (s.image fun x => -x 0 / x 1).exists_notMem
  let u := Real.sqrt (1 + t ^ 2)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hsq : (u : ℂ) ^ 2 = 1 + (t : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity)
  refine ⟨![1, t, (u : ℂ) * Complex.I], ?_, ?_⟩
  · simp [Fin.sum_univ_three, Matrix.cons_val_two, mul_pow, Complex.I_sq, hsq]
  intro x hx hz
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [project, Fin.sum_univ_three, Matrix.cons_val_two, hu.ne'] at hr hi
  have h1 : x 1 = 0 := by
    by_contra h
    exact ht (mem_image.mpr ⟨x, hx, (div_eq_iff h).mpr (by linarith)⟩)
  have h0 : x 0 = 0 := by simpa [h1] using hr
  apply hs
  have : x = 0 := by
    funext i
    fin_cases i <;> assumption
  rwa [← this]

/-- A real harmonic polynomial separating the origin from any finite
set of other points, with degree at most the size of the set. -/
theorem separator (s : Finset Point) (hs : 0 ∉ s) :
    ∃ f : Poly, DegreeLE f s.card ∧ laplacian f = 0 ∧ eval 0 f = 1 ∧
      ∀ x ∈ s, eval x f = 0 := by
  obtain ⟨ζ, null, hζ⟩ := avoiding s hs
  let u := ∏ y ∈ s, (project ζ 0 - project ζ y)
  have hu : u ≠ 0 := prod_ne_zero_iff.mpr fun y hy => by
    rw [show project ζ 0 = 0 by simp [project], zero_sub]
    exact neg_ne_zero.mpr (hζ y hy)
  obtain ⟨f, hd, hl, he⟩ := product null s u⁻¹
  refine ⟨f, hd, hl, ?_, ?_⟩
  · rw [he, mul_inv_cancel₀ hu, Complex.one_re]
  · intro x hx
    rw [he, prod_eq_zero (f := fun y => project ζ x - project ζ y) hx (sub_self _),
      zero_mul, Complex.zero_re]

end HarmonicSupport

variable {ι : Type*} [Fintype ι] {p : ι → Point} {w : ι → ℝ} {D : ℕ}

/-- The total signed weight at a point, including repetitions. -/
def siteWeight (p : ι → Point) (w : ι → ℝ) (x : Point) : ℝ :=
  ∑ i with p i = x, w i

/-- Distinct nonzero sites after merging and cancelling weights. -/
def activeSites (p : ι → Point) (w : ι → ℝ) : Finset Point :=
  (univ.image p).filter fun x => x ≠ 0 ∧ siteWeight p w x ≠ 0

private theorem siteWeight_zero {x : Point} (hx : x ∉ univ.image p) :
    siteWeight p w x = 0 := by
  apply sum_eq_zero
  intro i hi
  exact (hx (mem_image.mpr ⟨i, mem_univ i, (mem_filter.mp hi).2⟩)).elim

/-- Radius and signs are unrestricted. The origin may even occur, provided
its total weight is not already one. -/
theorem Reproduces.active_card_bound (rule : Reproduces p w D)
    (h0 : siteWeight p w 0 ≠ 1) : D + 1 ≤ (activeSites p w).card := by
  by_contra! small
  obtain ⟨f, hd, hl, ho, hz⟩ := HarmonicSupport.separator (activeSites p w)
    (by simp [activeSites])
  have h := rule f (fun e he => (hd e he).trans (Nat.le_of_lt_succ small)) hl
  rw [ho, ← sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem p (mem_univ i))
    (fun i => w i * eval (p i) f)] at h
  have grouped (x : Point) :
      ∑ i with p i = x, w i * eval (p i) f = siteWeight p w x * eval x f := by
    rw [siteWeight, sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [grouped] at h
  rw [sum_eq_single 0, ho, mul_one] at h
  · exact h0 h
  · intro x hx hn
    by_cases hne : siteWeight p w x ≠ 0
    · rw [hz x (mem_filter.mpr ⟨hx, hn, hne⟩), mul_zero]
    · rw [not_ne_iff.mp hne, zero_mul]
  · intro h
    rw [siteWeight_zero h, zero_mul]

/-- A signed harmonic rule at nonzero nodes needs at least one more node
than the degree of exactness. -/
theorem Reproduces.card_bound (rule : Reproduces p w D) (hne : ∀ i, p i ≠ 0) :
    D + 1 ≤ Fintype.card ι := by
  have h0 : siteWeight p w 0 = 0 := siteWeight_zero (by simp [hne])
  exact (rule.active_card_bound (by rw [h0]; exact zero_ne_one)).trans
    ((card_filter_le _ _).trans (card_image_le.trans (le_of_eq card_univ)))

/-- With the origin allowed, a single site suffices at every degree. -/
theorem reproduces_origin (D : ℕ) :
    Reproduces (fun _ : Unit => 0) (fun _ => 1) D := by
  intro f _ _
  simp

theorem origin_counterexample (hD : 0 < D) :
    ∃ (p : Unit → Point) (w : Unit → ℝ), Reproduces p w D ∧
      siteWeight p w 0 = 1 ∧ activeSites p w = ∅ ∧ Fintype.card Unit < D + 1 := by
  refine ⟨fun _ => 0, fun _ => 1, reproduces_origin D, ?_⟩
  simp [siteWeight, activeSites, hD]

end
end Max.Hypotheses.Electrostatics.TwoShell
