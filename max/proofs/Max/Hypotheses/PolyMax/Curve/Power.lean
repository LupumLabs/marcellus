import Max.Hypotheses.PolyMax.Curve.Bound
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-! # Polynomial Wronskian numerators for arbitrary real powers

Each column is a polynomial times the corresponding real power of a
positive polynomial. Clearing the same power in every row of a column
costs degree at most d times the number of columns.
-/

namespace Max.Hypotheses.PolyMax.Curve

open Filter Topology Polynomial Matrix Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {m d : ℕ} {L B : ι → ℝ[X]} {x : ℝ}

/-- Common domain of the positive real branches. -/
def Positive (B : ι → ℝ[X]) : Set ℝ := {t | ∀ i, 0 < (B i).eval t}

theorem analytic_eval (p : ℝ[X]) (x : ℝ) : AnalyticAt ℝ (fun t => p.eval t) x :=
  AnalyticOnNhd.eval_polynomial p x (Set.mem_univ _)

theorem positive_open [Fintype ι] (B : ι → ℝ[X]) : IsOpen (Positive B) := by
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  exact eventually_all.mpr fun i =>
    (analytic_eval (B i) t).continuousAt.eventually (lt_mem_nhds (ht i))

private def numerator (a b : ℝ[X]) (e : ℝ) : ℕ → ℝ[X]
  | 0 => a
  | n+1 =>
    let p := numerator a b e n
    derivative p * b + C (e - n) * (p * derivative b)

private def powers (L B : ι → ℝ[X]) (e : ι → ℝ) (i : ι) : Jet :=
  fun n t => (numerator (L i) (B i) (e i) n).eval t * (B i).eval t ^ (e i - n)

private theorem numerator_degree {a b : ℝ[X]} (ha : a.natDegree ≤ d)
    (hb : b.natDegree ≤ d) (e : ℝ) (r : ℕ) :
    (numerator a b e r).natDegree ≤ (r+1) * d := by
  induction r with
  | zero => simpa [numerator] using ha
  | succ r ih =>
    rw [numerator, Nat.succ_mul]
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (Nat.add_le_add
        ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans ih)) hb)
    · exact (natDegree_C_mul_le _ _).trans <| natDegree_mul_le.trans (Nat.add_le_add ih
        ((natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hb)))

private theorem powers_system (L : ι → ℝ[X]) (e : ι → ℝ)
    (hx : x ∈ Positive B) : SystemAt (powers L B e) x := by
  constructor
  · intro i n
    refine (analytic_eval _ x).mul ?_
    have a := analytic_eval (B i) x
    refine ((a.log (hx i)).mul (analyticAt_const (v := e i - n))).rexp.congr ?_
    filter_upwards [a.continuousAt.eventually (lt_mem_nhds (hx i))] with y hy
    exact (Real.rpow_def_of_pos hy _).symm
  · intro i n
    unfold powers
    have db := ((B i).hasDerivAt x).rpow_const (p := e i - n) (Or.inl (hx i).ne')
    convert! ((numerator (L i) (B i) (e i) n).hasDerivAt x).fun_mul db using 1
    simp only [numerator, eval_add, eval_mul, eval_C, Nat.cast_add, Nat.cast_one]
    have he : (B i).eval x ^ (e i - n) =
        (B i).eval x ^ (e i - n - 1) * (B i).eval x := by
      rw [← Real.rpow_add_one (hx i).ne', sub_add_cancel]
    rw [show e i - ((n : ℝ) + 1) = e i - n - 1 by ring, he]
    ring

private def cleared (L B : ι → ℝ[X]) (e : ι → ℝ) (v : Fin m → ι) :
    Matrix (Fin m) (Fin m) ℝ[X] :=
  Matrix.of fun r j =>
    numerator (L (v j)) (B (v j)) (e (v j)) r.val * (B (v j)) ^ (m - (r.val+1))

private theorem cleared_degree (hl : ∀ i, (L i).natDegree ≤ d)
    (hb : ∀ i, (B i).natDegree ≤ d) (e : ι → ℝ) (v : Fin m → ι) :
    (cleared L B e v).det.natDegree ≤ d * m^2 := by
  have entry (r j : Fin m) : (cleared L B e v r j).natDegree ≤ m*d := by
    simp only [cleared, Matrix.of_apply]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow]
    have le := Nat.add_le_add (numerator_degree (hl (v j)) (hb (v j)) (e (v j)) r.val)
      (Nat.mul_le_mul_left (m-(r.val+1)) (hb (v j)))
    rw [← Nat.add_mul, Nat.add_sub_of_le r.isLt] at le
    exact le
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans <| (sum_le_sum (fun j _ => entry (σ j) j)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_of_eq (by ring)

private theorem cleared_det (L : ι → ℝ[X]) (e : ι → ℝ) (v : Fin m → ι)
    (hx : x ∈ Positive B) :
    (matrix (powers L B e) v x).det ≠ 0 ↔ (cleared L B e v).det.eval x ≠ 0 := by
  let scale := fun j => (B (v j)).eval x ^ (e (v j) + 1 - m)
  let A := cleared L B e v
  have mat : matrix (powers L B e) v x = Matrix.of fun r j =>
      scale j * (evalRingHom x).mapMatrix A r j := by
    ext r j
    change _ = scale j * (A r j).eval x
    simp only [matrix, powers, scale, A, cleared, Matrix.of_apply, eval_mul, eval_pow]
    have he : e (v j) - r.val =
        (e (v j) + 1 - m) + (↑(m - (r.val+1)) : ℝ) := by
      rw [Nat.cast_sub r.isLt, Nat.cast_succ]
      ring
    rw [he, Real.rpow_add (hx (v j)), Real.rpow_natCast]
    ring
  have pos : 0 < ∏ j, scale j := prod_pos fun j _ => Real.rpow_pos_of_pos (hx (v j)) _
  rw [mat, det_mul_row, ← RingHom.map_det, mul_ne_zero_iff, and_iff_right pos.ne']
  rfl

private theorem powers_bound (hl : ∀ i, (L i).natDegree ≤ d)
    (hb : ∀ i, (B i).natDegree ≤ d) (e : ι → ℝ) :
    WronskianBound (powers L B e) (Positive B) d := by
  rintro m v ⟨x, hx, hn⟩
  let p := (cleared L B e v).det
  have nz : p ≠ 0 := by
    have h : p.eval x ≠ 0 := (cleared_det L e v hx).mp hn
    exact fun z => h (by rw [z, eval_zero])
  refine ⟨p.roots.toFinset, p.roots.toFinset_card_le.trans
    (p.card_roots'.trans (cleared_degree hl hb e v)), fun t ht => ?_⟩
  rw [cleared_det L e v ht, Multiset.mem_toFinset, mem_roots nz]
  rfl

/-- Real powers can vary independently across columns. Only isolated
zeros are counted, with no need to check identities on other components. -/
theorem count_powers [Fintype ι] {D : Set ℝ} {P : Finset ℝ}
    (hl : ∀ i, (L i).natDegree ≤ d) (hb : ∀ i, (B i).natDegree ≤ d) (e : ι → ℝ)
    (sub : D ⊆ Positive B) (away : ∀ x ∈ D, x ∉ P) (gaps : Across D P)
    (s : Finset ℝ) (root : ∀ x ∈ s, x ∈ D ∧
      Single (fun y => ∑ i, (L i).eval y * (B i).eval y ^ e i = 0) x) :
    s.card ≤ budget d P.card (Fintype.card ι) := by
  refine count_jet (positive_open B) (fun _ hx => powers_system L e hx)
    (powers_bound hl hb e) sub away gaps s ?_
  simpa [total, powers, numerator] using root

variable [Fintype ι]

theorem analytic_powers (L : ι → ℝ[X]) (e : ι → ℝ) (hx : x ∈ Positive B) :
    AnalyticAt ℝ (fun t => ∑ i, (L i).eval t * (B i).eval t ^ e i) x := by
  have he : total (powers L B e) 0 =
      fun t => ∑ i, (L i).eval t * (B i).eval t ^ e i := by
    funext t
    simp [total, powers, numerator]
  rw [← he]
  exact (powers_system L e hx).total_analytic 0

theorem single_of_nonzero {g : ℝ → ℝ} {D : Set ℝ} (connected : IsPreconnected D)
    (an : AnalyticOnNhd ℝ g D) (hx : x ∈ D) (zero : g x = 0)
    (nz : ∃ y ∈ D, g y ≠ 0) : Single (fun t => g t = 0) x := by
  refine ⟨zero, (an x hx).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_⟩
  intro ident
  obtain ⟨y, hy, ne⟩ := nz
  exact ne (an.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℝ))) connected hx ident hy)

/-- On any interval of positivity, one nonzero value suffices for
a bound on every finite set of distinct zeros, endpoints included. -/
theorem count_interval {D : Set ℝ}
    (hl : ∀ i, (L i).natDegree ≤ d) (hb : ∀ i, (B i).natDegree ≤ d) (e : ι → ℝ)
    (interval : D.OrdConnected) (pos : D ⊆ Positive B)
    (nz : ∃ y ∈ D, ∑ i, (L i).eval y * (B i).eval y ^ e i ≠ 0)
    (s : Finset ℝ) (root : ∀ x ∈ s, x ∈ D ∧ ∑ i, (L i).eval x * (B i).eval x ^ e i = 0) :
    s.card ≤ budget d 0 (Fintype.card ι) :=
  count_powers (P := ∅) hl hb e pos (fun _ _ => Finset.notMem_empty _)
    (fun _ hx _ hy _ _ => interval.out hx hy) s fun x hx =>
      ⟨(root x hx).1, single_of_nonzero interval.isPreconnected
        (fun _ ht => analytic_powers L e (pos ht)) (root x hx).1 (root x hx).2 nz⟩

/-- The real roots of all bases account for every gap in the domain.
A zero base gives an empty positive domain. -/
theorem positive_cuts (hb : ∀ i, (B i).natDegree ≤ d) :
    ∃ P : Finset ℝ, P.card ≤ Fintype.card ι * d ∧
      (∀ x ∈ Positive B, x ∉ P) ∧ Across (Positive B) P := by
  let P := univ.biUnion fun i => (B i).roots.toFinset
  have nz (t : ℝ) (i : ι) (h : 0 < (B i).eval t) : B i ≠ 0 := by
    intro zero
    simp [zero] at h
  have away (x) (hx : x ∈ Positive B) : x ∉ P := by
    intro bad
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp bad
    exact (hx i).ne' ((mem_roots (nz x i (hx i))).mp (Multiset.mem_toFinset.mp hi))
  refine ⟨P, ?_, away, ?_⟩
  · refine card_biUnion_le.trans <| (sum_le_sum fun i _ =>
      (B i).roots.toFinset_card_le.trans ((B i).card_roots'.trans (hb i))).trans ?_
    simp
  · intro a ha b hb _ gap t ht i
    by_contra! fail
    obtain ⟨y, hy, zero⟩ := intermediate_value_Icc' ht.1
      (fun u _ => (analytic_eval (B i) u).continuousAt.continuousWithinAt)
      (show (0 : ℝ) ∈ Set.Icc ((B i).eval t) ((B i).eval a) from ⟨fail, (ha i).le⟩)
    have mem : y ∈ P := mem_biUnion.mpr ⟨i, mem_univ _, Multiset.mem_toFinset.mpr
      ((mem_roots (nz a i (ha i))).mpr zero)⟩
    have left := hy.1.lt_of_ne fun eq => away a ha (eq.symm ▸ mem)
    have right := (hy.2.trans ht.2).lt_of_ne fun eq => away b hb (eq ▸ mem)
    exact gap y ⟨left, right⟩ mem

/-- One count over every interval of positivity simultaneously. -/
theorem count_all {s : Finset ℝ}
    (hl : ∀ i, (L i).natDegree ≤ d) (hb : ∀ i, (B i).natDegree ≤ d) (e : ι → ℝ)
    (root : ∀ x ∈ s, x ∈ Positive B ∧
      Single (fun y => ∑ i, (L i).eval y * (B i).eval y ^ e i = 0) x) :
    s.card ≤ budget d (Fintype.card ι * d) (Fintype.card ι) := by
  obtain ⟨P, size, away, gaps⟩ := positive_cuts hb
  refine (count_powers hl hb e (Set.Subset.refl _) away gaps s root).trans ?_
  unfold budget
  gcongr

/-- Identical vanishing or a finite set with a cubic bound. In particular
there is no independence condition on the polynomial bases. -/
theorem power_dichotomy {D : Set ℝ}
    (hl : ∀ i, (L i).natDegree ≤ d) (hb : ∀ i, (B i).natDegree ≤ d) (e : ι → ℝ)
    (interval : D.OrdConnected) (pos : D ⊆ Positive B) :
    let f := fun t => ∑ i, (L i).eval t * (B i).eval t ^ e i
    let Z := {x ∈ D | f x = 0}
    let n := Fintype.card ι
    (∀ x ∈ D, f x = 0) ∨ (Z.Finite ∧ Z.ncard ≤ n + d*(n^3 + n^2)) := by
  intro f Z n
  by_cases ident : ∀ x ∈ D, f x = 0
  · exact Or.inl ident
  push Not at ident
  have h (s : Finset ℝ) (hs : (↑s : Set ℝ) ⊆ Z) :
      s.card ≤ budget d 0 n :=
    count_interval hl hb e interval pos ident s fun _ hx => hs hx
  have fin : Z.Finite := by
    by_contra inf
    obtain ⟨s, sub, size⟩ := Set.Infinite.exists_subset_card_eq inf (budget d 0 n + 1)
    exact Nat.not_succ_le_self _ (size.symm.le.trans (h s sub))
  refine Or.inr ⟨fin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  simpa [budget] using h fin.toFinset (fun _ hx => fin.mem_toFinset.mp hx)

/-- The inverse-cube version in square-root notation. -/
theorem radical_dichotomy {D : Set ℝ}
    (hl : ∀ i, (L i).natDegree ≤ d) (hb : ∀ i, (B i).natDegree ≤ d)
    (interval : D.OrdConnected) (pos : D ⊆ Positive B) :
    let f := fun t => ∑ i, (L i).eval t / Real.sqrt ((B i).eval t) ^ 3
    let Z := {x ∈ D | f x = 0}
    let n := Fintype.card ι
    (∀ x ∈ D, f x = 0) ∨ (Z.Finite ∧ Z.ncard ≤ n + d*(n^3 + n^2)) := by
  intro f Z n
  let g := fun t => ∑ i, (L i).eval t * (B i).eval t ^ (-(3:ℝ)/2)
  have eq (t : ℝ) (ht : t ∈ D) : f t = g t := by
    refine sum_congr rfl fun i _ => ?_
    have h := (pos ht i).le
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h,
      show (-(3:ℝ)/2) = -(1/2 * (↑(3:ℕ) : ℝ)) by norm_num, Real.rpow_neg h]
  rcases power_dichotomy hl hb (fun _ => -(3:ℝ)/2) interval pos with ident | small
  · exact Or.inl fun t ht => (eq t ht).trans (ident t ht)
  · have seteq : Z = {x ∈ D | g x = 0} := by
      ext x
      exact and_congr_right fun hx => by rw [eq x hx]
    rw [seteq]
    exact Or.inr small

end
end Max.Hypotheses.PolyMax.Curve
