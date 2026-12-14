import Max.Arithmetic.DyadicDepth
import Max.Arithmetic.DyadicEvaluation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!. The coupled generators on a fixed, noncyclic input lattice.
The input here is freely chosen. At k = 3 it has index two inside
the slope-nine evaluation lattice after allowing odd denominators. -/

namespace Max.Arithmetic.DyadicIndex

open DyadicExchange Matrix

set_option autoImplicit false

/-- All maximal minors, with arbitrary ordered choices of columns. -/
def minor {I J : Type} [Fintype I] [DecidableEq I] (C : J → I → ℤ) (f : I → J) : ℤ :=
  (Matrix.of fun i j => C (f j) i).det

/-- A sharp depth records both the universal bound and attainment on the given domain. -/
def Sharp {I J : Type} [Fintype I] [DecidableEq I] (C : J → I → ℤ) (d : ℕ) : Prop :=
  IsLeast (Set.range fun f => depth (minor C f)) (d : ℕ∞)

theorem sharp_of_minor {I J : Type} [Fintype I] [DecidableEq I]
    {C : J → I → ℤ} {d : ℕ} (f : I → J) (upper : depth (minor C f) = d)
    (lower : ∀ g, (2 : ℤ) ^ d ∣ minor C g) : Sharp C d := by
  refine ⟨⟨f, upper⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  change (d : ℕ∞) ≤ depth (minor C g)
  rw [depth_eq, ← pow_dvd_iff_le_emultiplicity]
  exact lower g

abbrev Vec := Fin 3 → ℤ

/-- A basis with third generator d times the quadratic vector. -/
def basis (a d : ℤ) : Fin 3 → Vec :=
  ![![1, 1, 1], ![0, a, 2*a + a^2], ![0, 0, d*a^2]]

/-- The same input v supplies both terms of the middle column. -/
def coupled (h : ℤ) (v : Vec) : Fin 3 → Vec :=
  ![v, ![0, h*v 1, (2*h+h^2)*v 2], ![0, 0, 2*h^2*v 2]]

/-- The first coordinate selects the operator and the second selects its input.
Only V varies in the profile for fixed k. -/
def columns (k V : ℕ) (p : Fin 3 × Fin 3) : Vec :=
  coupled (2^V) (basis (2^k) 4 p.2) p.1

private def rows (t : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; -1, 1, 0; 1+t, -(2+t), 1]

/-- Put a = t m and h = t r. The same row calculation covers the common
scale d = 2 and the stronger scale d = 4 after stabilization. -/
private lemma scaled (t m r d : ℤ) (hd : d ∣ 4) (hm : d ∣ m*(m-1))
    (hr : d ∣ r*(r-1)) (h₂ : d ∣ 2*r) (ht : d ∣ t*r)
    (u j : Fin 3) :
    let v := coupled (t*r) (basis (t*m) 4 j) u
    t ∣ v 1 - v 0 ∧ d*t^2 ∣ (1+t)*v 0 - (2+t)*v 1 + v 2 := by
  have hmid : d ∣ r*((2+t*r)*(2+t*m)-(2+t)) := by
    rw [show r*((2+t*r)*(2+t*m)-(2+t)) =
      2*r + t*r*(2*m+2*r+t*r*m-1) by ring]
    exact dvd_add h₂ (dvd_mul_of_dvd_left ht _)
  obtain ⟨b, hb⟩ := hd
  obtain ⟨x, hx⟩ := hm
  obtain ⟨y, hy⟩ := hr
  obtain ⟨z, hz⟩ := hmid
  obtain ⟨w, hw⟩ := h₂
  have hbase : d*t^2 ∣ 4*(t*m)^2 := ⟨b*m^2, by linear_combination (t*m)^2 * hb⟩
  have hiso : d*t^2 ∣ 2*(t*r)^2 := ⟨w*r, by linear_combination t^2*r * hw⟩
  fin_cases u <;> fin_cases j <;> simp [basis, coupled]
  · exact ⟨x, by linear_combination t^2 * hx⟩
  · exact hbase
  · exact ⟨y, by linear_combination t^2 * hy⟩
  · exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
      z*m, by linear_combination t^2*m * hz⟩
  · exact dvd_mul_of_dvd_right hbase _
  · exact hiso
  · exact dvd_mul_of_dvd_left hiso _
  · exact dvd_mul_of_dvd_left hiso _

private lemma lower {k V s e : ℕ} {m r : ℤ}
    (ha : (2 : ℤ)^k = 2^s*m) (hh : (2 : ℤ)^V = 2^s*r)
    (hd : (2 : ℤ)^e ∣ 4) (hm : (2 : ℤ)^e ∣ m*(m-1)) (hr : (2 : ℤ)^e ∣ r*(r-1))
    (h₂ : (2 : ℤ)^e ∣ 2*r) (ht : (2 : ℤ)^e ∣ 2^s*r)
    (g : Fin 3 → Fin 3 × Fin 3) : (2 : ℤ)^(3*s+e) ∣ minor (columns k V) g := by
  let scales := ![0, s, e+2*s]
  rw [show 3*s+e = ∑ i, scales i by simp [scales, Fin.sum_univ_succ]; omega]
  apply DyadicEvaluation.pow_dvd_det_of_rows _ (rows (2^s)) scales
  · simp [rows, det_fin_three]
  intro i j
  have h := scaled _ _ _ _ hd hm hr h₂ ht (g j).1 (g j).2
  simp only [← ha, ← hh] at h
  fin_cases i <;> simp [rows, scales, Matrix.mul_apply, Fin.sum_univ_succ, columns]
  · simpa only [sub_eq_neg_add] using h.1
  · rw [pow_add, mul_comm 2 s, pow_mul]
    simpa only [sub_eq_add_neg, add_assoc, ← neg_mul, neg_add_rev] using h.2

private lemma consecutive (m : ℤ) : 2 ∣ m*(m-1) := by
  rcases Int.even_or_odd' m with ⟨w, hw | hw⟩ <;> rw [hw]
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · rw [add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

private lemma common {k V s : ℕ} (hs : 1 ≤ s) (ha : s ≤ k) (hh : s ≤ V) :
    ∀ g, (2 : ℤ)^(3*s+1) ∣ minor (columns k V) g := by
  obtain ⟨m, hm⟩ := pow_dvd_pow (2 : ℤ) ha
  obtain ⟨r, hr⟩ := pow_dvd_pow (2 : ℤ) hh
  exact lower hm hr (by decide) (consecutive m) (consecutive r) (dvd_mul_right _ _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ hs) _)

private theorem exact_power {z : ℤ} {s e : ℕ} (hz : z = 2^e * (2^s)^3) :
    depth z = ((3*s+e : ℕ) : ℕ∞) := by
  apply (depth_iff _ _).mpr
  refine ⟨1, odd_one, ?_⟩
  rw [hz, pow_add, mul_comm 3 s, pow_mul, mul_one, mul_comm]

theorem before {k V : ℕ} (hv : 3 ≤ V) (h : V ≤ k) : Sharp (columns k V) (3*V+1) := by
  apply sharp_of_minor ![(0,0), (1,0), (2,0)] _ (common (by omega) h le_rfl)
  apply exact_power
  simp [minor, columns, coupled, basis, det_fin_three]
  ring

theorem center {k : ℕ} (hk : 3 ≤ k) : Sharp (columns k (k+1)) (3*k+1) := by
  apply sharp_of_minor ![(0,0), (0,1), (1,0)] _ (common (by omega) le_rfl (by omega))
  apply exact_power
  simp [minor, columns, coupled, basis, det_fin_three, pow_succ]
  ring

theorem stable {k V : ℕ} (h : k+2 ≤ V) : Sharp (columns k V) (3*k+2) := by
  apply sharp_of_minor ![(0,0), (0,1), (0,2)]
  · apply exact_power
    simp [minor, columns, coupled, basis, det_fin_three]
    ring
  obtain ⟨w, hw⟩ := pow_dvd_pow (2 : ℤ) h
  rw [pow_add, mul_assoc] at hw
  have ha : (2 : ℤ)^k = 2^k*1 := by ring
  exact lower ha hw (by decide) (by decide)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

def profile (k V : ℕ) := 3 * min k V + if k+2 ≤ V then 2 else 1

/-- All admissible depths of the same fixed lattice, including the constant tail. -/
theorem profile_sharp {k V : ℕ} (hk : 3 ≤ k) (hv : 3 ≤ V) :
    Sharp (columns k V) (profile k V) := by
  by_cases h : V ≤ k
  · simpa [profile, min_eq_right h, show ¬k+2 ≤ V by omega] using before hv h
  by_cases h' : k+2 ≤ V
  · simpa [profile, min_eq_left (by omega : k ≤ V), h'] using stable h'
  obtain rfl : V = k+1 := by omega
  simpa [profile] using center hk

/-- These are minima of actual maximal minors. The middle value falls
one unit short of the discrete concavity inequality after doubling. -/
theorem concavity_failure {k : ℕ} (hk : 3 ≤ k) :
    Sharp (columns k k) (3*k+1) ∧ Sharp (columns k (k+1)) (3*k+1) ∧
    Sharp (columns k (k+2)) (3*k+2) ∧
    2 * profile k (k+1) + 1 = profile k k + profile k (k+2) := by
  refine ⟨before hk le_rfl, center hk, stable le_rfl, ?_⟩
  simp [profile]
  omega

/-- Integral span of the input basis. The two choices d = 2, 4 differ
by doubling exactly the final generator. -/
def lattice (a d : ℤ) := Submodule.span ℤ (Set.range (basis a d))

private lemma lattice_iff (a d : ℤ) (v : Vec) :
    v ∈ lattice a d ↔ a ∣ v 1 - v 0 ∧ d*a^2 ∣ (1+a)*v 0 - (2+a)*v 1 + v 2 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i <;> simp [basis]
      exact ⟨0, by ring⟩
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply]
      constructor
      · convert dvd_add hx.1 hy.1 using 1
        · rfl
        · ring
      · convert dvd_add hx.2 hy.2 using 1
        · rfl
        · ring
    | smul r x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul]
      constructor
      · convert dvd_mul_of_dvd_right hx.1 r using 1
        · rfl
        · ring
      · convert dvd_mul_of_dvd_right hx.2 r using 1
        · rfl
        · ring
  rintro ⟨⟨m, hm⟩, ⟨r, hr⟩⟩
  have hb (i) : basis a d i ∈ lattice a d := Submodule.subset_span (Set.mem_range_self _)
  have he : v = v 0 • basis a d 0 + m • basis a d 1 + r • basis a d 2 := by
    ext i
    fin_cases i <;> simp [basis]
    · linear_combination hm
    · linear_combination hr + (2+a)*hm
  rw [he]
  exact (lattice a d).add_mem
    ((lattice a d).add_mem ((lattice a d).smul_mem _ (hb 0)) ((lattice a d).smul_mem _ (hb 1)))
    ((lattice a d).smul_mem _ (hb 2))

/-- Two cosets, with distinct representatives for nonzero a. -/
theorem index_two {a : ℤ} (ha : a ≠ 0) :
    basis a 2 2 ∉ lattice a 4 ∧ ∀ v, v ∈ lattice a 2 ↔
      v ∈ lattice a 4 ∨ v - basis a 2 2 ∈ lattice a 4 := by
  constructor
  · simp [lattice_iff, basis]
    rintro ⟨w, hw⟩
    have : 2 = 4*w := mul_right_cancel₀ (pow_ne_zero 2 ha) (by linear_combination hw)
    omega
  intro v
  simp [lattice_iff, basis, ← add_sub_assoc, Matrix.vecHead, Matrix.vecTail]
  generalize (1+a)*v 0 - (2+a)*v 1 + v 2 = y
  have e : (2*a^2 ∣ y) ↔ 4*a^2 ∣ y ∨ 4*a^2 ∣ y - 2*a^2 := by
    constructor
    · rintro ⟨w, rfl⟩
      rcases Int.even_or_odd' w with ⟨q, hq | hq⟩ <;> rw [hq]
      · exact Or.inl ⟨q, by ring⟩
      · exact Or.inr ⟨q, by ring⟩
    · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
      · exact ⟨2*q, by linear_combination hq⟩
      · exact ⟨2*q+1, by linear_combination hq⟩
  rw [e, and_or_left]

/-- Even at a = 8 the counterexample lacks the translation stability
of the slope-nine evaluation lattice. -/
theorem unstable {a : ℤ} (ha : a ≠ 0) (h4 : 4 ∣ a) :
    ∃ v ∈ lattice a 4, (fun i : Fin 3 => (1+a)^i.val * v i) ∉ lattice a 4 := by
  refine ⟨basis a 4 1, Submodule.subset_span (Set.mem_range_self _), ?_⟩
  intro hv
  obtain ⟨w, hw⟩ := ((lattice_iff _ _ _).mp hv).2
  simp [basis] at hw
  have e : (2+a)*(1+a) = 4*w :=
    mul_right_cancel₀ (pow_ne_zero 2 ha) (by linear_combination hw)
  obtain ⟨q, hq⟩ := h4
  have : 2 = 4*(w-3*q-4*q^2) := by rw [hq] at e; linear_combination e
  omega

def nine (x : ℕ) : Vec := ![1, 9^x, (9^x)^2]

def nineSpan := Submodule.span ℤ (Set.range nine)

/-- On integral vectors the order-one slope-nine lattice, allowing odd
denominators, is exactly the larger lattice of the two-coset description.
Only the factor 45 is needed to return to the integral evaluation span. -/
theorem nine_iff (v : Vec) :
    v ∈ lattice 8 2 ↔ ∃ a : ℤ, Odd a ∧ a • v ∈ nineSpan := by
  have gen (x) : nine x ∈ nineSpan := Submodule.subset_span (Set.mem_range_self _)
  constructor
  · intro hv
    refine ⟨45, by decide, ?_⟩
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have h₁ : basis 8 2 1 ∈ nineSpan := by
        rw [show basis 8 2 1 = nine 1 - nine 0 by ext i; fin_cases i <;> rfl]
        exact nineSpan.sub_mem (gen 1) (gen 0)
      fin_cases i
      · exact nineSpan.smul_mem _ (gen 0)
      · exact nineSpan.smul_mem _ h₁
      · have he : (45 : ℤ) • basis 8 2 2 = nine 2 - nine 0 - (10 : ℤ) • basis 8 2 1 := by
          ext i
          fin_cases i <;> rfl
        change (45 : ℤ) • basis 8 2 2 ∈ nineSpan
        rw [he]
        exact nineSpan.sub_mem (nineSpan.sub_mem (gen 2) (gen 0)) (nineSpan.smul_mem _ h₁)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact nineSpan.add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact nineSpan.smul_mem r hx
  rintro ⟨a, ⟨q, hq⟩, hv⟩
  have le : nineSpan ≤ lattice 8 2 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    have h := Int.modEq_iff_dvd.mp ((show (1 : ℤ) ≡ 9 [ZMOD 8] by decide).pow x)
    rw [one_pow] at h
    apply (lattice_iff _ _ _).mpr
    simp [nine]
    obtain ⟨m, hm⟩ := h
    obtain ⟨r, hr⟩ := consecutive m
    refine ⟨⟨m, hm⟩, r, ?_⟩
    linear_combination (9^x+8*m-9)*hm + 64*hr
  have hc : IsCoprime (2 : ℤ) a := ⟨-q, 1, by rw [hq]; ring⟩
  obtain ⟨h₁, h₂⟩ := (lattice_iff _ _ _).mp (le hv)
  simp only [Pi.smul_apply, smul_eq_mul] at h₁ h₂
  rw [lattice_iff]
  constructor
  · apply (hc.pow_left (m := 3)).dvd_of_dvd_mul_left
    rwa [mul_sub]
  · apply (hc.pow_left (m := 7)).dvd_of_dvd_mul_left
    rw [mul_add, mul_sub, mul_left_comm a (1+8), mul_left_comm a (2+8)]
    exact h₂

end Max.Arithmetic.DyadicIndex
