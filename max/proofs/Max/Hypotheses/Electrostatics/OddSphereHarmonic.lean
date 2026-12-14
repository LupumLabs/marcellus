import Max.Hypotheses.Electrostatics.OddSphere
import Max.Hypotheses.Electrostatics.OddSphereMoments

/-! # One sphere under harmonic tests alone

If a homogeneous polynomial vanishes on a positive exact rule then its
square has zero moment. The Laplacian moment identity and the product
rule force each first derivative to vanish on the same nodes. Induction
and Euler's identity give injectivity, without an area integral.
-/

namespace Max.Hypotheses.Electrostatics.TwoShell

set_option autoImplicit false
noncomputable section

open Module

variable {ι : Type*} [Fintype ι] {p : ι → Point} {w : ι → ℝ} {R : ℝ}
  {n D : ℕ} {f : Poly}

namespace Fischer

private def coord : Fin 3 → Poly := ![X 1 0 0, X 0 1 0, X 0 0 1]

private theorem coord_mem (j : Fin 3) : coord j ∈ homogeneous 1 := by
  fin_cases j <;> exact X_mem rfl

private theorem eval_coord (x : Point) (j : Fin 3) : eval x (coord j) = x j := by
  fin_cases j <;> simp [coord, eval_X, monomial, Matrix.cons_val_two]

private theorem euler (hf : f ∈ homogeneous n) :
    ∑ j, times (coord j) (deriv j f) = (n : ℝ) • f := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,rfl,rfl⟩ := h
    have shift (k : ℕ) (F : ℕ → Poly) : (k : ℝ) • F (1 + (k - 1)) = (k : ℝ) • F k := by
      cases k <;> simp [add_comm]
    simp only [Fin.sum_univ_three, deriv_X, coord, Matrix.cons_val_zero, Matrix.cons_val_one,
      show ∀ u v w : Poly, ![u,v,w] 2 = w from fun _ _ _ => rfl, map_smul, times_X,
      zero_add, Nat.cast_add, add_smul]
    rw [shift a (fun i => X i b c), shift b (fun i => X a i c), shift c (fun i => X a b i)]
  | zero => simp
  | add _ _ _ _ h h' => simp only [map_add, Finset.sum_add_distrib, h, h', smul_add]
  | smul r _ _ h => simp only [map_smul, ← Finset.smul_sum, h, smul_comm r]

private theorem constant (hf : f ∈ homogeneous 0) : f = eval 0 f • X 0 0 0 := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,b,c,e,rfl⟩ := h
    simp [show a = 0 by omega, show b = 0 by omega, show c = 0 by omega, eval_X, monomial]
  | zero => simp
  | add _ _ _ _ h h' => rw [map_add, add_smul, ← h, ← h']
  | smul r _ _ h => rw [map_smul, smul_eq_mul, mul_smul, ← h]

private theorem deriv_vanishes (sphere : ∀ i, radiusSq (p i) = R) (hr : 0 < R)
    (pos : ∀ i, 0 < w i) (rule : Reproduces p w D) (hn : 2*n ≤ D)
    (hf : f ∈ homogeneous n) (hz : ∀ i, eval (p i) f = 0) :
    ∀ j i, eval (p i) (deriv j f) = 0 := by
  have h := laplacian_moment sphere rule (by omega) (times_mem hf hf)
  have hz' : moment p w (times f f) = 0 := by
    simp [moment_apply, eval_times _ hf hf, hz]
  rw [hz', mul_zero] at h
  have hi := (mul_eq_zero.mp h).resolve_left hr.ne'
  simp only [moment_apply, laplacian_product _ hf hf, hz, mul_zero, add_zero,
    zero_add, ← sq] at hi
  have hs i (_ : i ∈ Finset.univ) :
      0 ≤ w i * (2 * ∑ j, eval (p i) (deriv j f) ^ 2) :=
    mul_nonneg (pos i).le (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  intro j i
  have he := (Finset.sum_eq_zero_iff_of_nonneg hs).mp hi i (Finset.mem_univ i)
  have ht := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pos i).ne')).resolve_left
    (by norm_num)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
    ht j (Finset.mem_univ j))

/-- The degree-`n` homogeneous evaluation map is injective already at
degree `2n` of harmonic exactness. -/
theorem detects (sphere : ∀ i, radiusSq (p i) = R) (hr : 0 < R) (pos : ∀ i, 0 < w i)
    (rule : Reproduces p w D) (hn : 2*n ≤ D) (hf : f ∈ homogeneous n)
    (hz : ∀ i, eval (p i) f = 0) : f = 0 := by
  induction n generalizing f with
  | zero =>
    have h := rule f (fun e he => (degree hf e he).trans (Nat.zero_le _))
      (laplacian_small hf (by decide))
    simp only [hz, mul_zero, Finset.sum_const_zero] at h
    exact (constant hf).trans (by rw [← h, zero_smul])
  | succ n ih =>
    have hd (j) := ih (by omega) (deriv_mem j hf)
      (deriv_vanishes sphere hr pos rule hn hf hz j)
    have he := (euler hf).symm
    simp only [hd, map_zero, Finset.sum_const_zero] at he
    exact (smul_eq_zero.mp he).resolve_left (by positivity)

private abbrev Triangle (n : ℕ) := Σ i : Fin (n + 1), Fin (i.val + 1)

private theorem twice_card (n : ℕ) : 2 * Fintype.card (Triangle n) = (n + 1) * (n + 2) := by
  simp only [Triangle, Fintype.card_sigma, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => i + 1)]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; nlinarith

private theorem dim_le [FiniteDimensional ℝ (homogeneous n)] :
    (n + 1) * (n + 2) ≤ 2 * finrank ℝ (homogeneous n) := by
  let e : Triangle n → Exponent := fun i => (n - i.1.val, i.1.val - i.2.val, i.2.val)
  have hi : Function.Injective e := by
    intro i j h
    simp only [e, Prod.mk.injEq] at h
    have h1 : i.1 = j.1 := Fin.ext (by omega)
    exact Sigma.ext h1 ((Fin.heq_ext_iff (by rw [h1])).mpr h.2.2)
  let v : Triangle n → homogeneous n := fun i =>
    ⟨X (n - i.1.val) (i.1.val - i.2.val) i.2.val, X_mem (by omega)⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp (homogeneous n).subtype
    ((Finsupp.linearIndependent_single_one ℝ Exponent).comp e hi)
  rw [← twice_card]
  exact Nat.mul_le_mul_left _ hv.fintype_card_le_finrank

private theorem avoiding (sphere : ∀ i, radiusSq (p i) = R) (hr : 0 < R) :
    ∃ l ∈ homogeneous 1, ∀ i, eval (p i) l ≠ 0 := by
  obtain ⟨l, hl⟩ := SpherePolynomial.exists_avoiding_kernels (E := homogeneous 1)
    (fun i => (eval (p i)).domRestrict (homogeneous 1)) (by
      intro i hi
      have hz (j) : p i j = 0 := by
        rw [← eval_coord (p i) j]
        exact LinearMap.congr_fun hi ⟨coord j, coord_mem j⟩
      have h := sphere i
      simp only [radiusSq, hz, sq, zero_mul, Finset.sum_const_zero] at h
      exact hr.ne h)
  exact ⟨l.val, l.property, hl⟩

/-- A positive rule on a single sphere that reproduces the origin for
every harmonic polynomial through degree `2n+1` needs at least
`(n+1)(n+2)` nodes. The common squared radius may be any positive real. -/
theorem odd_card_bound (sphere : ∀ i, radiusSq (p i) = R) (hr : 0 < R)
    (pos : ∀ i, 0 < w i) (rule : Reproduces p w D) (hn : 2*n+1 ≤ D) :
    (n + 1) * (n + 2) ≤ Fintype.card ι := by
  let A : homogeneous n →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi fun i => (eval (p i)).domRestrict (homogeneous n)
  have detect (f : homogeneous n) (hz : ∀ i, A f i = 0) : f = 0 :=
    Subtype.ext (detects sphere hr pos rule (by omega) f.property hz)
  have hinj : Function.Injective A := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr fun f hf => detect f (congrFun hf))
  haveI := Module.Finite.of_injective A hinj
  obtain ⟨l, hl, hne⟩ := avoiding sphere hr
  refine (dim_le (n := n)).trans (SpherePolynomial.card_bound_of_isotropic (E := homogeneous n) A
    (fun i => w i * eval (p i) l) ?_ ?_)
  · intro f
    have hg := times_mem (times_mem f.property f.property) hl
    have he := odd_zero sphere rule hn (f := times (times f.val f.val) l)
      (by rwa [two_mul])
    rw [moment_apply] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_times _ (times_mem f.property f.property) hl, eval_times _ f.property f.property]
    change w i * eval (p i) l * eval (p i) f.val ^ 2 = _
    ring
  · intro f hz
    exact detect f fun i => sq_eq_zero_iff.mp ((mul_eq_zero.mp (hz i)).resolve_left
      (mul_ne_zero (pos i).ne' (hne i)))

end Fischer

/-- In particular no positive degree-seven formula with fewer than
twenty nodes can have just one nonzero radius. -/
theorem Reproduces.seven_card_bound (rule : Reproduces p w 7)
    (sphere : ∀ i, radiusSq (p i) = R) (hr : 0 < R) (pos : ∀ i, 0 < w i) :
    20 ≤ Fintype.card ι :=
  Fischer.odd_card_bound (n := 3) sphere hr pos rule le_rfl

end
end Max.Hypotheses.Electrostatics.TwoShell
