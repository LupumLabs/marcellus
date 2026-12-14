import Navier.Stokes3Analytic.Lattice
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The energy form of a finite centre and the Schur completion.

Coefficient level throughout: `energy w = ∑ ‖w l‖²` and `enstrophy w = ∑ |kappa l|² ‖w l‖²`
carry no cell volume (the physical norms are `cellVolume` times these, `30` on the fixture
torus, and the factor cancels from every inequality here). The strain form of a centre `z` is
`strain z w = ∑ Re ⟪w l, convolve w z l⟫`, the coefficient form of `∫ w · ((w · ∇) z)` in the
convention of `Bilinear.convolve`; the energy form is `ν enstrophy + strain`.

For a finite solenoidal centre and a real `w` of finite energy, `|strain z w| ≤ H₀(z)/2 energy w`
with `H₀ = H 0`: the triple sum is symmetrised under `l ↦ m - l` for each centre mode `m`, and
the symmetric kernel is bounded by Bessel's inequality for the orthogonal pair `kappa m`,
`conj (z m)`. The Schur completion completes the square in the high variable of any real inner
product space. `coercive_of_schur` assembles both: on the high modes `ν enstrophy ≥ ν N² energy`
and the strain bound give the uniform bound `d`, the cross term is a finite sum over the
reachable high columns, and the positive semidefinite Schur matrix in the coordinates of any
spanning family of low fields gives coercivity on all admissible fields. -/

namespace Navier.Stokes3Analytic.Energy

open Bilinear Lattice

/-! ### The forms -/

/-- Coefficient energy `∑ ‖w l‖²`. -/
noncomputable def energy (w : Coeff) : ℝ := ∑' l, ‖w l‖ ^ 2

/-- Finite energy. -/
def InE (w : Coeff) : Prop := Summable fun l => ‖w l‖ ^ 2

/-- Coefficient enstrophy `∑ |kappa l|² ‖w l‖²`. -/
noncomputable def enstrophy (L : Lengths) (w : Coeff) : ℝ := ∑' l, ‖kappa L l‖ ^ 2 * ‖w l‖ ^ 2

/-- Finite enstrophy. -/
def InD (L : Lengths) (w : Coeff) : Prop := Summable fun l => ‖kappa L l‖ ^ 2 * ‖w l‖ ^ 2

/-- Polarised energy. -/
noncomputable def energyPair (u v : Coeff) : ℝ := ∑' l, (inner ℂ (u l) (v l)).re

/-- Polarised enstrophy. -/
noncomputable def enstrophyPair (L : Lengths) (u v : Coeff) : ℝ :=
  ∑' l, ‖kappa L l‖ ^ 2 * (inner ℂ (u l) (v l)).re

/-- Polarised strain form `∑ Re ⟪u l, convolve v z l⟫`, the coefficients of `∫ u · ((v · ∇) z)`. -/
noncomputable def strainPair (L : Lengths) (z u v : Coeff) : ℝ :=
  ∑' l, (inner ℂ (u l) (convolve L v z l)).re

/-- Strain form of the centre `z`. -/
noncomputable def strain (L : Lengths) (z w : Coeff) : ℝ := strainPair L z w w

/-- Energy form `ν enstrophy + strain` of the centre `z`. -/
noncomputable def energyForm (ν : ℝ) (L : Lengths) (z w : Coeff) : ℝ :=
  ν * enstrophy L w + strain L z w

/-- Fields the coercivity statement ranges over. -/
def Admissible (Λ : AddSubgroup Mode) (L : Lengths) (w : Coeff) : Prop :=
  Supported Λ w ∧ IsReal w ∧ MeanZero w ∧ Solenoidal L w ∧ InE w ∧ InD L w

/-- Coercivity of the energy form at level `α` on admissible fields. -/
def Coercive (ν : ℝ) (L : Lengths) (Λ : AddSubgroup Mode) (z : Coeff) (α : ℝ) : Prop :=
  ∀ w, Admissible Λ L w → α * energy w ≤ energyForm ν L z w

/-- `z` vanishes off the finite set `s`. -/
def FiniteSupport (s : Finset Mode) (z : Coeff) : Prop := ∀ m ∉ s, z m = 0

/-- The summand of `strainPair` at centre mode `m` and output mode `l`. -/
noncomputable def pairTerm (L : Lengths) (z u v : Coeff) (m l : Mode) : ℝ :=
  (inner ℂ (u l) (term L v z l m)).re

/-! ### Elementary facts -/

theorem energy_nonneg (w : Coeff) : 0 ≤ energy w := tsum_nonneg fun _ => by positivity

theorem two_mul_le_sq (a b : ℝ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]

theorem H_zero_eq_sum {L : Lengths} {s : Finset Mode} {z : Coeff} (centre : FiniteSupport s z) :
    H 0 L z = ∑ m ∈ s, ‖kappa L m‖ * ‖z m‖ := by
  rw [H, tsum_eq_sum (s := s) fun m hm => by simp [centre m hm]]
  simp [weight]

theorem summable_norm_mul {u v : Coeff} (hu : InE u) (hv : InE v) (e f : Mode ≃ Mode) :
    Summable fun l => ‖u (e l)‖ * ‖v (f l)‖ := by
  have su : Summable fun l => ‖u (e l)‖ ^ 2 := e.summable_iff.mpr hu
  have sv : Summable fun l => ‖v (f l)‖ ^ 2 := f.summable_iff.mpr hv
  refine ((su.add sv).div_const 2).of_nonneg_of_le (fun _ => by positivity) fun l => ?_
  have := two_mul_le_sq ‖u (e l)‖ ‖v (f l)‖
  linarith

theorem tsum_norm_mul_le {u v : Coeff} (hu : InE u) (hv : InE v) (e f : Mode ≃ Mode) :
    ∑' l, ‖u (e l)‖ * ‖v (f l)‖ ≤ (energy u + energy v) / 2 := by
  have su : Summable fun l => ‖u (e l)‖ ^ 2 := e.summable_iff.mpr hu
  have sv : Summable fun l => ‖v (f l)‖ ^ 2 := f.summable_iff.mpr hv
  have eu : ∑' l, ‖u (e l)‖ ^ 2 = energy u := e.tsum_eq fun l => ‖u l‖ ^ 2
  have ev : ∑' l, ‖v (f l)‖ ^ 2 = energy v := f.tsum_eq fun l => ‖v l‖ ^ 2
  calc ∑' l, ‖u (e l)‖ * ‖v (f l)‖ ≤ ∑' l, (‖u (e l)‖ ^ 2 + ‖v (f l)‖ ^ 2) / 2 :=
        Summable.tsum_le_tsum (fun l => by have := two_mul_le_sq ‖u (e l)‖ ‖v (f l)‖; linarith)
          (summable_norm_mul hu hv e f) ((su.add sv).div_const 2)
    _ = (energy u + energy v) / 2 := by rw [tsum_div_const, Summable.tsum_add su sv, eu, ev]

theorem term_eq_zero_of {L : Lengths} {v z : Coeff} {l m : Mode} (zero : z m = 0) :
    term L v z l m = 0 := by
  simp [term, zero]

theorem norm_pairTerm_le (L : Lengths) (z u v : Coeff) (m l : Mode) :
    |pairTerm L z u v m l| ≤ ‖kappa L m‖ * ‖z m‖ * (‖u l‖ * ‖v (l - m)‖) := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc ‖u l‖ * ‖term L v z l m‖ ≤ ‖u l‖ * (‖kappa L m‖ * ‖v (l - m)‖ * ‖z m‖) :=
        mul_le_mul_of_nonneg_left (norm_term_le L v z l m) (norm_nonneg _)
    _ = _ := by ring

theorem summable_pairTerm (L : Lengths) (z : Coeff) {u v : Coeff} (hu : InE u) (hv : InE v)
    (m : Mode) : Summable fun l => pairTerm L z u v m l := by
  refine Summable.of_norm_bounded (((summable_norm_mul hu hv (Equiv.refl _)
    (Equiv.subRight m)).mul_left (‖kappa L m‖ * ‖z m‖))) fun l => ?_
  rw [Real.norm_eq_abs]
  exact norm_pairTerm_le L z u v m l

theorem convolve_eq_sum {L : Lengths} {s : Finset Mode} {z : Coeff} (centre : FiniteSupport s z)
    (v : Coeff) (l : Mode) : convolve L v z l = ∑ m ∈ s, term L v z l m :=
  tsum_eq_sum fun m hm => term_eq_zero_of (centre m hm)

/-- The strain pairing as a finite sum over centre modes of absolutely summable series. -/
theorem strainPair_eq_sum {L : Lengths} {s : Finset Mode} {z u v : Coeff}
    (centre : FiniteSupport s z) (hu : InE u) (hv : InE v) :
    strainPair L z u v = ∑ m ∈ s, ∑' l, pairTerm L z u v m l := by
  rw [strainPair, ← Summable.tsum_finsetSum fun m _ => summable_pairTerm L z hu hv m]
  refine tsum_congr fun l => ?_
  rw [convolve_eq_sum centre, inner_sum, Complex.re_sum]
  rfl

/-! ### The symmetric strain kernel -/

/-- For `⟪k, y⟫ = 0`: `|⟪k, a⟫⟪y, b⟫ + ⟪k, b⟫⟪y, a⟫| ≤ |k| |y| |a| |b|`, by Bessel's inequality
for the orthonormal pair `k / |k|`, `y / |y|`. -/
theorem norm_sym_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {k y : E}
    (orth : inner ℂ k y = 0) (a b : E) :
    ‖inner ℂ k a * inner ℂ y b + inner ℂ k b * inner ℂ y a‖ ≤ ‖k‖ * ‖y‖ * (‖a‖ * ‖b‖) := by
  by_cases hk : k = 0
  · simp [hk]
  by_cases hy : y = 0
  · simp [hy]
  have nk : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have ny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set u : E := ((‖k‖⁻¹ : ℝ) : ℂ) • k with u_def
  set v : E := ((‖y‖⁻¹ : ℝ) : ℂ) • y with v_def
  have norm_u : ‖u‖ = 1 := by
    rw [u_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr nk.le),
      inv_mul_cancel₀ nk.ne']
  have norm_v : ‖v‖ = 1 := by
    rw [v_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ny.le),
      inv_mul_cancel₀ ny.ne']
  have uv : inner ℂ u v = 0 := by
    rw [u_def, v_def, inner_smul_left, inner_smul_right, orth]
    simp
  have ortho : Orthonormal ℂ ![u, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [inner_self_eq_norm_sq_to_K, norm_u, norm_v, uv, inner_eq_zero_symm.mp uv]
  have bessel : ∀ x : E, ‖inner ℂ u x‖ ^ 2 + ‖inner ℂ v x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    have := ortho.sum_inner_products_le x (s := Finset.univ)
    simpa [Fin.sum_univ_two] using this
  have scale_k : ∀ x : E, ‖inner ℂ k x‖ = ‖k‖ * ‖inner ℂ u x‖ := fun x => by
    rw [u_def, inner_smul_left, norm_mul, Complex.conj_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr nk.le), ← mul_assoc, mul_inv_cancel₀ nk.ne', one_mul]
  have scale_y : ∀ x : E, ‖inner ℂ y x‖ = ‖y‖ * ‖inner ℂ v x‖ := fun x => by
    rw [v_def, inner_smul_left, norm_mul, Complex.conj_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr ny.le), ← mul_assoc, mul_inv_cancel₀ ny.ne', one_mul]
  set a1 := ‖inner ℂ u a‖
  set a2 := ‖inner ℂ v a‖
  set b1 := ‖inner ℂ u b‖
  set b2 := ‖inner ℂ v b‖
  have ba := bessel a
  have bb := bessel b
  have core : a1 * b2 + b1 * a2 ≤ ‖a‖ * ‖b‖ := by
    have sq : (a1 * b2 + b1 * a2) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
      nlinarith [sq_nonneg (a1 * b1 - a2 * b2), sq_nonneg a1, sq_nonneg a2, sq_nonneg b1,
        sq_nonneg b2, mul_le_mul ba bb (by positivity) (by positivity)]
    have : 0 ≤ ‖a‖ * ‖b‖ := by positivity
    nlinarith [sq_nonneg (a1 * b2 + b1 * a2 - ‖a‖ * ‖b‖), norm_nonneg (inner ℂ u a),
      norm_nonneg (inner ℂ v b), norm_nonneg (inner ℂ u b), norm_nonneg (inner ℂ v a)]
  calc ‖inner ℂ k a * inner ℂ y b + inner ℂ k b * inner ℂ y a‖
      ≤ ‖inner ℂ k a‖ * ‖inner ℂ y b‖ + ‖inner ℂ k b‖ * ‖inner ℂ y a‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ = ‖k‖ * ‖y‖ * (a1 * b2 + b1 * a2) := by rw [scale_k, scale_k, scale_y, scale_y]; ring
    _ ≤ ‖k‖ * ‖y‖ * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left core (by positivity)

/-- Componentwise conjugate, so that `⟪conjVec y, v⟫ = ∑ y_i v_i`. -/
noncomputable def conjVec (y : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => starRingEnd ℂ (y i)

theorem inner_conjVec (y v : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (conjVec y) v = ∑ i, y i * v i := by
  simp [conjVec, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem norm_conjVec (y : EuclideanSpace ℂ (Fin 3)) : ‖conjVec y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [conjVec]

theorem inner_kappaC_conjVec {L : Lengths} {z : Coeff} (solenoidal : Solenoidal L z) (m : Mode) :
    inner ℂ (kappaC L m) (conjVec (z m)) = 0 := by
  have h := congrArg (starRingEnd ℂ) (solenoidal m)
  simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero] at h
  simpa [kappaC, conjVec, PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h

theorem inner_of_isReal {w : Coeff} (real : IsReal w) (l : Mode) (y : EuclideanSpace ℂ (Fin 3)) :
    inner ℂ (w l) y = inner ℂ (conjVec y) (w (-l)) := by
  rw [inner_conjVec]
  simp [PiLp.inner_apply, RCLike.inner_apply, real l]

/-- The summand of the strain of a real field in bilinear form. -/
theorem pairTerm_of_isReal {L : Lengths} {z w : Coeff} (real : IsReal w) (m l : Mode) :
    pairTerm L z w w m l = (Complex.I * (inner ℂ (kappaC L m) (w (l - m)) *
      inner ℂ (conjVec (z m)) (w (-l)))).re := by
  rw [pairTerm, term, inner_smul_right, inner_smul_right, inner_of_isReal real, dot_eq_inner]

/-- The per-mode strain bound: `|∑_l pairTerm m l| ≤ |kappa m| |z m| energy w / 2`. -/
theorem abs_tsum_pairTerm_le {L : Lengths} {z w : Coeff} (solenoidal : Solenoidal L z)
    (real : IsReal w) (hw : InE w) (m : Mode) :
    |∑' l, pairTerm L z w w m l| ≤ ‖kappa L m‖ * ‖z m‖ / 2 * energy w := by
  set g : Mode → ℝ := fun l => pairTerm L z w w m l with g_def
  set σ : Mode ≃ Mode := Equiv.subLeft m
  have sg : Summable g := summable_pairTerm L z hw hw m
  have sgσ : Summable (g ∘ σ) := σ.summable_iff.mpr sg
  have swap : ∑' l, g (σ l) = ∑' l, g l := σ.tsum_eq g
  have pair : ∀ l, |g l + g (σ l)| ≤ ‖kappa L m‖ * ‖z m‖ * (‖w (l - m)‖ * ‖w (-l)‖) := by
    intro l
    have e1 : σ l - m = -l := by simp [σ]
    have e2 : -(σ l) = l - m := by simp [σ]
    rw [g_def]
    simp only
    rw [pairTerm_of_isReal real, pairTerm_of_isReal real, e1, e2, ← Complex.add_re, ← mul_add]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, ← norm_kappaC, ← norm_conjVec (z m)]
    have := norm_sym_le (inner_kappaC_conjVec solenoidal m) (w (l - m)) (w (-l))
    calc _ = ‖inner ℂ (kappaC L m) (w (l - m)) * inner ℂ (conjVec (z m)) (w (-l)) +
          inner ℂ (kappaC L m) (w (-l)) * inner ℂ (conjVec (z m)) (w (l - m))‖ := by
            rw [mul_comm (inner ℂ (kappaC L m) (w (-l)))]
      _ ≤ _ := this
  have prod_sum := summable_norm_mul hw hw (Equiv.subRight m) (Equiv.neg Mode)
  have prod_le := tsum_norm_mul_le hw hw (Equiv.subRight m) (Equiv.neg Mode)
  simp only [Equiv.subRight_apply, Equiv.neg_apply] at prod_sum prod_le
  have two : 2 * ∑' l, g l = ∑' l, (g l + g (σ l)) := by
    have := Summable.tsum_add sg sgσ
    simp only [Function.comp_apply] at this
    rw [this, swap]
    ring
  have sabs : Summable fun l => |g l + g (σ l)| :=
    (prod_sum.mul_left (‖kappa L m‖ * ‖z m‖)).of_nonneg_of_le (fun _ => abs_nonneg _) pair
  have bound : |2 * ∑' l, g l| ≤ ‖kappa L m‖ * ‖z m‖ * energy w := by
    rw [two]
    calc |∑' l, (g l + g (σ l))| ≤ ∑' l, |g l + g (σ l)| := by
          have := norm_tsum_le_tsum_norm (f := fun l => g l + g (σ l))
            (by simpa only [Real.norm_eq_abs] using sabs)
          simpa only [Real.norm_eq_abs] using this
      _ ≤ ∑' l, ‖kappa L m‖ * ‖z m‖ * (‖w (l - m)‖ * ‖w (-l)‖) :=
          Summable.tsum_le_tsum pair sabs (prod_sum.mul_left _)
      _ = ‖kappa L m‖ * ‖z m‖ * ∑' l, ‖w (l - m)‖ * ‖w (-l)‖ := tsum_mul_left
      _ ≤ ‖kappa L m‖ * ‖z m‖ * energy w :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [abs_mul, abs_two] at bound
  rw [div_mul_eq_mul_div, le_div_iff₀ two_pos]
  linarith

/-! ### The `H₀/2` lemma -/

/-- The strain bound: for a finite solenoidal centre and a real field of finite energy,
`|strain z w| ≤ H₀(z)/2 energy w`. -/
theorem strain_le {L : Lengths} {s : Finset Mode} {z w : Coeff} (centre : FiniteSupport s z)
    (solenoidal : Solenoidal L z) (real : IsReal w) (hw : InE w) :
    |strain L z w| ≤ H 0 L z / 2 * energy w := by
  rw [strain, strainPair_eq_sum centre hw hw, H_zero_eq_sum centre, Finset.sum_div,
    Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun m _ => abs_tsum_pairTerm_le solenoidal real hw m)

theorem FiniteSupport.mono {s t : Finset Mode} {z : Coeff} (hz : FiniteSupport s z)
    (le : s ⊆ t) : FiniteSupport t z := fun m hm => hz m fun h => hm (le h)

theorem FiniteSupport.sub {s t : Finset Mode} {z z' : Coeff} (hz : FiniteSupport s z)
    (hz' : FiniteSupport t z') : FiniteSupport (s ∪ t) (z - z') := fun m hm => by
  rw [Finset.mem_union, not_or] at hm
  simp [hz m hm.1, hz' m hm.2]

theorem solenoidal_sub {L : Lengths} {z z' : Coeff} (hz : Solenoidal L z)
    (hz' : Solenoidal L z') : Solenoidal L (z - z') := fun l => by
  simp only [Pi.sub_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, hz l, hz' l,
    sub_zero]

theorem pairTerm_sub_centre (L : Lengths) (z z' u v : Coeff) (m l : Mode) :
    pairTerm L (z - z') u v m l = pairTerm L z u v m l - pairTerm L z' u v m l := by
  simp only [pairTerm, term, Pi.sub_apply, smul_sub, inner_sub_right, Complex.sub_re]

/-- The strain pairing is affine in the centre. -/
theorem strainPair_sub_centre {L : Lengths} {s t : Finset Mode} {z z' u v : Coeff}
    (hz : FiniteSupport s z) (hz' : FiniteSupport t z') (hu : InE u) (hv : InE v) :
    strainPair L (z - z') u v = strainPair L z u v - strainPair L z' u v := by
  rw [strainPair_eq_sum (hz.sub hz') hu hv,
    strainPair_eq_sum (hz.mono Finset.subset_union_left) hu hv,
    strainPair_eq_sum (hz'.mono Finset.subset_union_right) hu hv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [pairTerm_sub_centre]
  exact Summable.tsum_sub (summable_pairTerm L z hu hv m) (summable_pairTerm L z' hu hv m)

/-- The perturbation lemma: `|Q_z w - Q_z' w| ≤ H₀(z - z')/2 energy w`. -/
theorem energyForm_sub_le {ν : ℝ} {L : Lengths} {s t : Finset Mode} {z z' w : Coeff}
    (hz : FiniteSupport s z) (hz' : FiniteSupport t z') (sz : Solenoidal L z)
    (sz' : Solenoidal L z') (real : IsReal w) (hw : InE w) :
    |energyForm ν L z w - energyForm ν L z' w| ≤ H 0 L (z - z') / 2 * energy w := by
  have difference : energyForm ν L z w - energyForm ν L z' w = strain L (z - z') w := by
    rw [energyForm, energyForm, strain, strain, strain, strainPair_sub_centre hz hz' hw hw]
    ring
  rw [difference]
  exact strain_le (hz.sub hz') (solenoidal_sub sz sz') real hw

/-- With `B = leray ∘ convolve`, the strain of a solenoidal mean-zero field is
`∑ Re ⟪w l, B w z l⟫`: the Leray projector drops against `w`. -/
theorem strain_eq_B {L : Lengths} {z w : Coeff} (solenoidal : Solenoidal L w) (mean : MeanZero w) :
    strain L z w = ∑' l, (inner ℂ (w l) (B L w z l)).re := by
  refine tsum_congr fun l => ?_
  by_cases zero : l = 0
  · subst zero
    rw [mean]
    simp
  · have orth : inner ℂ (w l) (kappaC L l) = 0 := by
      rw [← inner_conj_symm, ← dot_eq_inner]
      simp [dot, solenoidal l]
    simp [B, leray, zero, inner_sub_right, inner_smul_right, orth]

/-! ### The Schur completion -/

open Matrix

/-- Gram matrix of a finite family in a real inner product space. -/
noncomputable def gram {ι E : Type*} [Inner ℝ E] (c : ι → E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => inner ℝ (c i) (c j)

theorem quadratic_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, x i * x j * M i j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quadratic_gram {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ι → E) (x : ι → ℝ) : x ⬝ᵥ (gram c *ᵥ x) = ‖∑ i, x i • c i‖ ^ 2 := by
  rw [quadratic_eq, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gram, Matrix.of_apply, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The scalar core of the completion: `-2 √V √e + t e + V / t ≥ 0` for `t = d - α > 0`. -/
theorem schur_scalar {α d A G V X Q e : ℝ} (gap : α < d) (hV : 0 ≤ V) (he : 0 ≤ e)
    (low : α * G + (d - α)⁻¹ * V ≤ A) (cross : -(2 * (√V * √e)) ≤ X) (high : d * e ≤ Q) :
    α * (G + e) ≤ A + X + Q := by
  set t := d - α with t_def
  have ht : 0 < t := sub_pos.mpr gap
  have inv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
  have expand : t⁻¹ * (√V - t * √e) ^ 2 = t⁻¹ * V - 2 * (√V * √e) + t * e := by
    calc t⁻¹ * (√V - t * √e) ^ 2 = t⁻¹ * √V ^ 2 - 2 * (t⁻¹ * t) * (√V * √e) +
          (t⁻¹ * t) * t * √e ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hV, Real.sq_sqrt he, inv]; ring
  have nonneg : 0 ≤ t⁻¹ * (√V - t * √e) ^ 2 := mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _)
  nlinarith

/-- The Schur completion, coordinate-free in the high variable. The low variable has
coordinates `x : ι → ℝ` with Gram matrix `G`; the high variable `h : Y` enters the cross term
through `r h` in a real inner product space `E`, where `‖r h‖² ≤ eQ h` (for `Y = E`, `r = id`,
`eQ = ‖·‖²`); the cross map is `Fᵀ x = ∑ x i • c i`, so `F Fᵀ = gram c`. If `qQ ≥ d eQ`,
`d > α` and `H - α G - (d - α)⁻¹ gram c` is positive semidefinite, then
`q(x, h) = xᵀ H x + 2 ⟪Fᵀ x, r h⟫ + qQ h ≥ α (xᵀ G x + eQ h)`. -/
theorem schur_completion {ι E Y : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H G : Matrix ι ι ℝ} {c : ι → E} {r : Y → E} {qQ eQ : Y → ℝ}
    {α d : ℝ} (gap : α < d) (high : ∀ h, d * eQ h ≤ qQ h) (restrict : ∀ h, ‖r h‖ ^ 2 ≤ eQ h)
    (schur : ∀ x, 0 ≤ x ⬝ᵥ ((H - α • G - (d - α)⁻¹ • gram c) *ᵥ x)) (x : ι → ℝ) (h : Y) :
    α * (x ⬝ᵥ (G *ᵥ x) + eQ h) ≤
      x ⬝ᵥ (H *ᵥ x) + 2 * inner ℝ (∑ i, x i • c i) (r h) + qQ h := by
  set v := ∑ i, x i • c i
  have low := schur x
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, quadratic_gram] at low
  have he : 0 ≤ eQ h := (sq_nonneg _).trans (restrict h)
  have norm_r : ‖r h‖ ≤ √(eQ h) := by
    rw [← Real.sqrt_sq (norm_nonneg (r h))]
    exact Real.sqrt_le_sqrt (restrict h)
  have cross : -(2 * (√(‖v‖ ^ 2) * √(eQ h))) ≤ 2 * inner ℝ v (r h) := by
    rw [Real.sqrt_sq (norm_nonneg v)]
    have := neg_abs_le (inner ℝ v (r h))
    have := abs_real_inner_le_norm v (r h)
    nlinarith [mul_le_mul_of_nonneg_left norm_r (norm_nonneg v)]
  exact schur_scalar gap (sq_nonneg _) he (by linarith) cross (high h)

/-- `schur_completion` from `Matrix.PosSemidef`. -/
theorem schur_completion_of_posSemidef {ι E Y : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H G : Matrix ι ι ℝ} {c : ι → E} {r : Y → E} {qQ eQ : Y → ℝ}
    {α d : ℝ} (gap : α < d) (high : ∀ h, d * eQ h ≤ qQ h) (restrict : ∀ h, ‖r h‖ ^ 2 ≤ eQ h)
    (schur : (H - α • G - (d - α)⁻¹ • gram c).PosSemidef) (x : ι → ℝ) (h : Y) :
    α * (x ⬝ᵥ (G *ᵥ x) + eQ h) ≤
      x ⬝ᵥ (H *ᵥ x) + 2 * inner ℝ (∑ i, x i • c i) (r h) + qQ h :=
  schur_completion gap high restrict (fun x => by simpa using schur.dotProduct_mulVec_nonneg x)
    x h

/-- The Schur completion with the high variable in `E` itself. -/
theorem schur_completion_inner {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H G : Matrix ι ι ℝ} {c : ι → E} {qQ : E → ℝ} {α d : ℝ}
    (gap : α < d) (high : ∀ h, d * ‖h‖ ^ 2 ≤ qQ h)
    (schur : (H - α • G - (d - α)⁻¹ • gram c).PosSemidef) (x : ι → ℝ) (h : E) :
    α * (x ⬝ᵥ (G *ᵥ x) + ‖h‖ ^ 2) ≤ x ⬝ᵥ (H *ᵥ x) + 2 * inner ℝ (∑ i, x i • c i) h + qQ h :=
  schur_completion_of_posSemidef (r := id) (eQ := fun h => ‖h‖ ^ 2) gap high (fun _ => le_rfl)
    schur x h

theorem gram_transpose {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ι → E) : (gram c)ᵀ = gram c := by
  ext i j
  simp [gram, real_inner_comm]

/-- The Gram form of the high side: if the columns `c i = ∑ C i j • e j` lie in the span of a
family `e` with invertible Gram matrix `G_Q = gram e`, then
`gram c = F G_Q⁻¹ Fᵀ` with `F i j = ⟪c i, e j⟫`. -/
theorem gram_eq_of_coords {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : κ → E) (C : Matrix ι κ ℝ) (c : ι → E)
    (hc : ∀ i, c i = ∑ j, C i j • e j) (unit : IsUnit (gram e).det) :
    gram c = Matrix.of (fun i j => inner ℝ (c i) (e j)) * (gram e)⁻¹ *
      (Matrix.of fun i j => inner ℝ (c i) (e j))ᵀ := by
  have hF : Matrix.of (fun i j => inner ℝ (c i) (e j)) = C * gram e := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, hc, sum_inner, real_inner_smul_left, gram]
  have hG : gram c = C * gram e * Cᵀ := by
    ext i l
    simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hc, sum_inner,
      inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hF, hG, Matrix.transpose_mul, gram_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gram e)⁻¹, Matrix.nonsing_inv_mul _ unit, Matrix.one_mul]

/-! ### The cut at `N` -/

/-- Modes with `|kappa l| ≤ N`. -/
noncomputable def lowPart (L : Lengths) (N : ℝ) (w : Coeff) : Coeff :=
  fun l => if ‖kappa L l‖ ≤ N then w l else 0

/-- Modes with `|kappa l| > N`. -/
noncomputable def highPart (L : Lengths) (N : ℝ) (w : Coeff) : Coeff :=
  fun l => if ‖kappa L l‖ ≤ N then 0 else w l

theorem lowPart_add_highPart (L : Lengths) (N : ℝ) (w : Coeff) :
    lowPart L N w + highPart L N w = w := by
  funext l
  simp only [Pi.add_apply, lowPart, highPart]
  split_ifs <;> simp

theorem norm_sq_split (L : Lengths) (N : ℝ) (w : Coeff) (l : Mode) :
    ‖w l‖ ^ 2 = ‖lowPart L N w l‖ ^ 2 + ‖highPart L N w l‖ ^ 2 := by
  simp only [lowPart, highPart]
  split_ifs <;> simp

theorem norm_lowPart_le (L : Lengths) (N : ℝ) (w : Coeff) (l : Mode) :
    ‖lowPart L N w l‖ ≤ ‖w l‖ := by
  simp only [lowPart]
  split_ifs <;> simp

theorem norm_highPart_le (L : Lengths) (N : ℝ) (w : Coeff) (l : Mode) :
    ‖highPart L N w l‖ ≤ ‖w l‖ := by
  simp only [highPart]
  split_ifs <;> simp

theorem InE.lowPart {L : Lengths} {N : ℝ} {w : Coeff} (hw : InE w) : InE (lowPart L N w) :=
  hw.of_nonneg_of_le (fun _ => by positivity) fun l =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_lowPart_le L N w l) 2

theorem InE.highPart {L : Lengths} {N : ℝ} {w : Coeff} (hw : InE w) : InE (highPart L N w) :=
  hw.of_nonneg_of_le (fun _ => by positivity) fun l =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_highPart_le L N w l) 2

theorem InD.lowPart {L : Lengths} {N : ℝ} {w : Coeff} (hw : InD L w) : InD L (lowPart L N w) :=
  hw.of_nonneg_of_le (fun _ => by positivity) fun l => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_lowPart_le L N w l) 2) (by positivity)

theorem InD.highPart {L : Lengths} {N : ℝ} {w : Coeff} (hw : InD L w) :
    InD L (highPart L N w) :=
  hw.of_nonneg_of_le (fun _ => by positivity) fun l => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_highPart_le L N w l) 2) (by positivity)

theorem energy_split {L : Lengths} {N : ℝ} {w : Coeff} (hw : InE w) :
    energy w = energy (lowPart L N w) + energy (highPart L N w) := by
  rw [energy, energy, energy, ← Summable.tsum_add hw.lowPart hw.highPart]
  exact tsum_congr (norm_sq_split L N w)

theorem enstrophy_split {L : Lengths} {N : ℝ} {w : Coeff} (hw : InD L w) :
    enstrophy L w = enstrophy L (lowPart L N w) + enstrophy L (highPart L N w) := by
  rw [enstrophy, enstrophy, enstrophy, ← Summable.tsum_add hw.lowPart hw.highPart]
  exact tsum_congr fun l => by rw [norm_sq_split L N w l]; ring

theorem norm_kappa_neg (L : Lengths) (l : Mode) : ‖kappa L (-l)‖ = ‖kappa L l‖ := by
  rw [kappa_neg, norm_neg]

theorem isReal_lowPart {L : Lengths} {N : ℝ} {w : Coeff} (real : IsReal w) :
    IsReal (lowPart L N w) := fun l i => by
  simp only [lowPart, norm_kappa_neg]
  split_ifs <;> simp [real l i]

theorem isReal_highPart {L : Lengths} {N : ℝ} {w : Coeff} (real : IsReal w) :
    IsReal (highPart L N w) := fun l i => by
  simp only [highPart, norm_kappa_neg]
  split_ifs <;> simp [real l i]

theorem solenoidal_lowPart {L : Lengths} {N : ℝ} {w : Coeff} (sol : Solenoidal L w) :
    Solenoidal L (lowPart L N w) := fun l => by
  simp only [lowPart]
  split_ifs
  · exact sol l
  · simp

theorem solenoidal_highPart {L : Lengths} {N : ℝ} {w : Coeff} (sol : Solenoidal L w) :
    Solenoidal L (highPart L N w) := fun l => by
  simp only [highPart]
  split_ifs
  · simp
  · exact sol l

theorem supported_lowPart {Λ : AddSubgroup Mode} {L : Lengths} {N : ℝ} {w : Coeff}
    (supp : Supported Λ w) : Supported Λ (lowPart L N w) := fun l hl => by
  simp [lowPart, supp l hl]

theorem meanZero_lowPart {L : Lengths} {N : ℝ} {w : Coeff} (mean : MeanZero w) :
    MeanZero (lowPart L N w) := by
  simp only [MeanZero] at mean ⊢
  simp [lowPart, mean]

theorem highPart_low {L : Lengths} {N : ℝ} {w : Coeff} {k : Mode} (low : ‖kappa L k‖ ≤ N) :
    highPart L N w k = 0 := by
  simp [highPart, low]

theorem lowPart_high {L : Lengths} {N : ℝ} {w : Coeff} {k : Mode} (high : N < ‖kappa L k‖) :
    lowPart L N w k = 0 := by
  simp [lowPart, not_le.mpr high]

/-- On the high modes `ν N² energy ≤ ν enstrophy`. -/
theorem enstrophy_highPart {ν N : ℝ} {L : Lengths} {w : Coeff} (viscosity : 0 ≤ ν)
    (cutoff : 0 ≤ N) (hE : InE w) (hD : InD L w) :
    ν * N ^ 2 * energy (highPart L N w) ≤ ν * enstrophy L (highPart L N w) := by
  rw [mul_assoc, energy, ← tsum_mul_left]
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun l => ?_)
    (hE.highPart.mul_left _) hD.highPart) viscosity
  by_cases low : ‖kappa L l‖ ≤ N
  · simp [highPart_low low]
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ cutoff (not_le.mp low).le 2

/-! ### Bilinearity of the strain pairing -/

theorem term_add_left (L : Lengths) (v v' z : Coeff) (l m : Mode) :
    term L (v + v') z l m = term L v z l m + term L v' z l m := by
  simp only [term, Pi.add_apply, dot_eq_inner, inner_add_right, add_smul, smul_add]

theorem InE.add {u v : Coeff} (hu : InE u) (hv : InE v) : InE (u + v) := by
  refine ((Summable.add hu hv).mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun l => ?_
  have := norm_add_le (u l) (v l)
  have := two_mul_le_sq ‖u l‖ ‖v l‖
  simp only [Pi.add_apply]
  nlinarith [norm_nonneg (u l + v l), norm_nonneg (u l), norm_nonneg (v l)]

theorem strainPair_add_left {L : Lengths} {s : Finset Mode} {z u u' v : Coeff}
    (centre : FiniteSupport s z) (hu : InE u) (hu' : InE u') (hv : InE v) :
    strainPair L z (u + u') v = strainPair L z u v + strainPair L z u' v := by
  rw [strainPair_eq_sum centre (hu.add hu') hv, strainPair_eq_sum centre hu hv,
    strainPair_eq_sum centre hu' hv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Summable.tsum_add (summable_pairTerm L z hu hv m) (summable_pairTerm L z hu' hv m)]
  refine tsum_congr fun l => ?_
  simp only [pairTerm, Pi.add_apply, inner_add_left, Complex.add_re]

theorem strainPair_add_right {L : Lengths} {s : Finset Mode} {z u v v' : Coeff}
    (centre : FiniteSupport s z) (hu : InE u) (hv : InE v) (hv' : InE v') :
    strainPair L z u (v + v') = strainPair L z u v + strainPair L z u v' := by
  rw [strainPair_eq_sum centre hu (hv.add hv'), strainPair_eq_sum centre hu hv,
    strainPair_eq_sum centre hu hv', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Summable.tsum_add (summable_pairTerm L z hu hv m) (summable_pairTerm L z hu hv' m)]
  refine tsum_congr fun l => ?_
  simp only [pairTerm, term_add_left, inner_add_right, Complex.add_re]

/-- The strain of `u + v` splits into the two diagonal strains and the cross term. -/
theorem strain_add {L : Lengths} {s : Finset Mode} {z u v : Coeff} (centre : FiniteSupport s z)
    (hu : InE u) (hv : InE v) :
    strain L z (u + v) =
      strain L z u + (strainPair L z u v + strainPair L z v u) + strain L z v := by
  rw [strain, strainPair_add_left centre hu hv (hu.add hv), strainPair_add_right centre hu hu hv,
    strainPair_add_right centre hv hu hv, strain, strain]
  ring

/-! ### Finite combinations -/

/-- The field `∑ x i • b i` of real coordinates `x` in a family `b`. -/
noncomputable def combo {ι : Type*} [Fintype ι] (b : ι → Coeff) (x : ι → ℝ) : Coeff :=
  fun l => ∑ i, ((x i : ℝ) : ℂ) • b i l

theorem combo_finiteSupport {ι : Type*} [Fintype ι] {P : Finset Mode} {b : ι → Coeff}
    (basis : ∀ i, FiniteSupport P (b i)) (x : ι → ℝ) : FiniteSupport P (combo b x) :=
  fun l hl => by simp [combo, basis _ l hl]

theorem re_inner_sum_sum {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (a b : ι → E) (x y : ι → ℝ) :
    (inner ℂ (∑ i, ((x i : ℝ) : ℂ) • a i) (∑ j, ((y j : ℝ) : ℂ) • b j)).re =
      ∑ i, ∑ j, x i * y j * (inner ℂ (a i) (b j)).re := by
  rw [sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]

theorem term_combo {ι : Type*} [Fintype ι] (L : Lengths) (b : ι → Coeff) (y : ι → ℝ)
    (z : Coeff) (l m : Mode) :
    term L (combo b y) z l m = ∑ j, ((y j : ℝ) : ℂ) • term L (b j) z l m := by
  simp only [term, combo, dot_eq_inner, inner_sum, inner_smul_right, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm Complex.I, mul_comm Complex.I, mul_assoc]

/-- A double coordinate expansion commutes with an outer finite sum. -/
theorem sum_expand {ι α : Type*} [Fintype ι] (P : Finset α) (f : α → ι → ι → ℝ) (x : ι → ℝ) :
    ∑ l ∈ P, ∑ i, ∑ j, x i * x j * f l i j = ∑ i, ∑ j, x i * x j * ∑ l ∈ P, f l i j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

theorem energyPair_eq_sum {P : Finset Mode} {u : Coeff} (hu : FiniteSupport P u) (v : Coeff) :
    energyPair u v = ∑ l ∈ P, (inner ℂ (u l) (v l)).re :=
  tsum_eq_sum fun l hl => by simp [hu l hl]

theorem enstrophyPair_eq_sum (L : Lengths) {P : Finset Mode} {u : Coeff}
    (hu : FiniteSupport P u) (v : Coeff) :
    enstrophyPair L u v = ∑ l ∈ P, ‖kappa L l‖ ^ 2 * (inner ℂ (u l) (v l)).re :=
  tsum_eq_sum fun l hl => by simp [hu l hl]

theorem energy_eq_energyPair (u : Coeff) : energy u = energyPair u u :=
  tsum_congr fun l => by rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl

theorem enstrophy_eq_enstrophyPair (L : Lengths) (u : Coeff) :
    enstrophy L u = enstrophyPair L u u :=
  tsum_congr fun l => by rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (u l)]; rfl

/-- The strain pairing of a finitely supported `u` against any `v`, as a finite double sum. -/
theorem strainPair_eq_finite {L : Lengths} {s P : Finset Mode} {z u : Coeff}
    (centre : FiniteSupport s z) (hu : FiniteSupport P u) (v : Coeff) :
    strainPair L z u v = ∑ l ∈ P, ∑ m ∈ s, pairTerm L z u v m l := by
  rw [strainPair, tsum_eq_sum (s := P) fun l hl => by simp [hu l hl]]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [convolve_eq_sum centre, inner_sum, Complex.re_sum]
  rfl

/-! ### The low block -/

/-- Energy Gram matrix `G_P` of a family of low fields. -/
noncomputable def lowGram {ι : Type*} (b : ι → Coeff) : Matrix ι ι ℝ :=
  Matrix.of fun i j => energyPair (b i) (b j)

/-- Matrix `H_P` of the energy form on a family of low fields (strain symmetrised). -/
noncomputable def lowMatrix {ι : Type*} (ν : ℝ) (L : Lengths) (z : Coeff) (b : ι → Coeff) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => ν * enstrophyPair L (b i) (b j) +
    (strainPair L z (b i) (b j) + strainPair L z (b j) (b i)) / 2

theorem energy_combo {ι : Type*} [Fintype ι] {P : Finset Mode} {b : ι → Coeff}
    (basis : ∀ i, FiniteSupport P (b i)) (x : ι → ℝ) :
    energy (combo b x) = x ⬝ᵥ (lowGram b *ᵥ x) := by
  rw [energy_eq_energyPair, energyPair_eq_sum (combo_finiteSupport basis x), quadratic_eq]
  simp only [combo, re_inner_sum_sum]
  rw [sum_expand]
  simp only [lowGram, Matrix.of_apply, energyPair_eq_sum (basis _)]

theorem enstrophy_combo {ι : Type*} [Fintype ι] (L : Lengths) {P : Finset Mode}
    {b : ι → Coeff} (basis : ∀ i, FiniteSupport P (b i)) (x : ι → ℝ) :
    enstrophy L (combo b x) = ∑ i, ∑ j, x i * x j * enstrophyPair L (b i) (b j) := by
  rw [enstrophy_eq_enstrophyPair, enstrophyPair_eq_sum L (combo_finiteSupport basis x)]
  simp only [combo, re_inner_sum_sum, Finset.mul_sum]
  simp only [enstrophyPair_eq_sum L (basis _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem pairTerm_combo {ι : Type*} [Fintype ι] (L : Lengths) (z : Coeff) (b : ι → Coeff)
    (x : ι → ℝ) (m l : Mode) :
    pairTerm L z (combo b x) (combo b x) m l =
      ∑ i, ∑ j, x i * x j * pairTerm L z (b i) (b j) m l := by
  rw [pairTerm, term_combo]
  exact re_inner_sum_sum _ _ x x

theorem strain_combo {ι : Type*} [Fintype ι] {L : Lengths} {s P : Finset Mode} {z : Coeff}
    {b : ι → Coeff} (centre : FiniteSupport s z) (basis : ∀ i, FiniteSupport P (b i))
    (x : ι → ℝ) :
    strain L z (combo b x) = ∑ i, ∑ j, x i * x j * strainPair L z (b i) (b j) := by
  rw [strain, strainPair_eq_finite centre (combo_finiteSupport basis x)]
  simp only [pairTerm_combo]
  simp only [sum_expand s]
  rw [sum_expand]
  simp only [strainPair_eq_finite centre (basis _)]

theorem quadratic_lowMatrix {ι : Type*} [Fintype ι] {ν : ℝ} {L : Lengths} {s P : Finset Mode}
    {z : Coeff} {b : ι → Coeff} (centre : FiniteSupport s z)
    (basis : ∀ i, FiniteSupport P (b i)) (x : ι → ℝ) :
    x ⬝ᵥ (lowMatrix ν L z b *ᵥ x) = ν * enstrophy L (combo b x) + strain L z (combo b x) := by
  rw [quadratic_eq, enstrophy_combo L basis, strain_combo centre basis]
  have swap : ∑ i, ∑ j, x i * x j * strainPair L z (b j) (b i) =
      ∑ i, ∑ j, x i * x j * strainPair L z (b i) (b j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have split : ∑ i, ∑ j, x i * x j * lowMatrix ν L z b i j =
      ν * ∑ i, ∑ j, x i * x j * enstrophyPair L (b i) (b j) +
        (∑ i, ∑ j, x i * x j * strainPair L z (b i) (b j) +
          ∑ i, ∑ j, x i * x j * strainPair L z (b j) (b i)) / 2 := by
    simp only [lowMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_div, ←
      Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [split, swap]
  ring

/-! ### The cross map -/

/-- The adjoint summand: `Re ⟪a, i (kappa m · b) y⟫ = Re ⟪b, adjointTerm a y m⟫`. -/
noncomputable def adjointTerm (L : Lengths) (a y : EuclideanSpace ℂ (Fin 3)) (m : Mode) :
    EuclideanSpace ℂ (Fin 3) :=
  starRingEnd ℂ (Complex.I * inner ℂ a y) • kappaC L m

/-- Cross coefficients of a low field `u`: `strainPair z u v + strainPair z v u` is
`∑_k Re ⟪v k, crossCoeff u k⟫` (`cross_eq`). -/
noncomputable def crossCoeff (L : Lengths) (s : Finset Mode) (z u : Coeff) : Coeff :=
  fun k => ∑ m ∈ s, (term L u z k m + adjointTerm L (u (k + m)) (z m) m)

/-- Modes `p + m` and `p - m` with `p ∈ P`, `m ∈ s`. -/
def crossSupport (P s : Finset Mode) : Finset Mode :=
  (P ×ˢ s).image (fun p => p.1 + p.2) ∪ (P ×ˢ s).image (fun p => p.1 - p.2)

/-- The high columns of the cross map: reachable modes with `|kappa k| > N`. -/
noncomputable def crossColumns (L : Lengths) (N : ℝ) (P s : Finset Mode) : Finset Mode := by
  classical exact (crossSupport P s).filter fun k => N < ‖kappa L k‖

/-- Gram matrix `F Fᵀ` of the cross map with columns `crossCoeff / 2` on `crossColumns`. -/
noncomputable def crossGram {ι : Type*} (L : Lengths) (N : ℝ) (s P : Finset Mode) (z : Coeff)
    (b : ι → Coeff) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (1 / 4) * ∑ k ∈ crossColumns L N P s,
    (inner ℂ (crossCoeff L s z (b i) k) (crossCoeff L s z (b j) k)).re

theorem pairTerm_eq_adjoint (L : Lengths) (z u v : Coeff) (m l : Mode) :
    pairTerm L z u v m l = (inner ℂ (v (l - m)) (adjointTerm L (u l) (z m) m)).re := by
  rw [pairTerm, term, adjointTerm, inner_smul_right, inner_smul_right, inner_smul_right,
    ← inner_conj_symm (v (l - m)) (kappaC L m), ← dot_eq_inner, ← map_mul, Complex.conj_re]
  congr 1
  ring

theorem adjointTerm_zero (L : Lengths) (y : EuclideanSpace ℂ (Fin 3)) (m : Mode) :
    adjointTerm L 0 y m = 0 := by
  simp [adjointTerm]

theorem term_zero_input {L : Lengths} {u z : Coeff} {k m : Mode} (zero : u (k - m) = 0) :
    term L u z k m = 0 := by
  simp [term, dot, zero]

theorem mem_crossSupport_add {P s : Finset Mode} {p m : Mode} (hp : p ∈ P) (hm : m ∈ s) :
    p + m ∈ crossSupport P s :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr ⟨hp, hm⟩, rfl⟩)

theorem mem_crossSupport_sub {P s : Finset Mode} {p m : Mode} (hp : p ∈ P) (hm : m ∈ s) :
    p - m ∈ crossSupport P s :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr ⟨hp, hm⟩, rfl⟩)

theorem mem_crossColumns {L : Lengths} {N : ℝ} {P s : Finset Mode} {k : Mode} :
    k ∈ crossColumns L N P s ↔ k ∈ crossSupport P s ∧ N < ‖kappa L k‖ := by
  classical
  simp [crossColumns]

/-- Off `crossColumns`, a high field or the cross summands vanish. -/
theorem off_columns {L : Lengths} {N : ℝ} {P s : Finset Mode} {k : Mode}
    (hk : k ∉ crossColumns L N P s) : ‖kappa L k‖ ≤ N ∨ k ∉ crossSupport P s := by
  rw [mem_crossColumns, not_and_or, not_lt] at hk
  exact hk.symm

/-- The cross term of a low field `u` against a high field `v` is a finite sum over the high
columns reachable from the support of `u` through the support of the centre. -/
theorem cross_eq {L : Lengths} {N : ℝ} {s P : Finset Mode} {z u v : Coeff}
    (centre : FiniteSupport s z) (hu : FiniteSupport P u)
    (high : ∀ k, ‖kappa L k‖ ≤ N → v k = 0) :
    strainPair L z u v + strainPair L z v u =
      ∑ k ∈ crossColumns L N P s, (inner ℂ (v k) (crossCoeff L s z u k)).re := by
  set T := crossColumns L N P s
  have hterm : ∀ k ∉ crossSupport P s, ∀ m ∈ s, term L u z k m = 0 := by
    intro k hk m hm
    refine term_zero_input (hu _ fun h => hk ?_)
    simpa using mem_crossSupport_add h hm
  have hadj : ∀ k ∉ crossSupport P s, ∀ m ∈ s, u (k + m) = 0 := by
    intro k hk m hm
    exact hu _ fun h => hk (by simpa using mem_crossSupport_sub h hm)
  -- the forward part
  have forward : strainPair L z v u =
      ∑ k ∈ T, ∑ m ∈ s, (inner ℂ (v k) (term L u z k m)).re := by
    rw [strainPair, tsum_eq_sum (s := T)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [convolve_eq_sum centre, inner_sum, Complex.re_sum]
    · intro k hk
      rcases off_columns hk with low | out
      · simp [high k low]
      · rw [convolve_eq_sum centre, Finset.sum_eq_zero fun m hm => hterm k out m hm]
        simp
  -- the adjoint part, one centre mode at a time
  have backward : strainPair L z u v =
      ∑ m ∈ s, ∑ k ∈ T, (inner ℂ (v k) (adjointTerm L (u (k + m)) (z m) m)).re := by
    rw [strainPair_eq_finite centre hu, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    set g : Mode → ℝ := fun k => (inner ℂ (v k) (adjointTerm L (u (k + m)) (z m) m)).re
    have left : ∑ l ∈ P, pairTerm L z u v m l = ∑' l, g (l - m) := by
      rw [tsum_eq_sum (s := P)]
      · refine Finset.sum_congr rfl fun l _ => ?_
        simp only [g, sub_add_cancel, pairTerm_eq_adjoint]
      · intro l hl
        simp [g, hu l hl, adjointTerm_zero]
    have shift : ∑' l, g (l - m) = ∑' k, g k := (Equiv.subRight m).tsum_eq g
    have right : ∑' k, g k = ∑ k ∈ T, g k := by
      refine tsum_eq_sum fun k hk => ?_
      rcases off_columns hk with low | out
      · simp [g, high k low]
      · simp [g, hadj k out m hm, adjointTerm_zero]
    rw [left, shift, right]
  rw [forward, backward, Finset.sum_comm (s := s), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [crossCoeff, inner_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_add_right, Complex.add_re, add_comm]

theorem adjointTerm_sum {ι : Type*} [Fintype ι] (L : Lengths) (a : ι → EuclideanSpace ℂ (Fin 3))
    (x : ι → ℝ) (y : EuclideanSpace ℂ (Fin 3)) (m : Mode) :
    adjointTerm L (∑ i, ((x i : ℝ) : ℂ) • a i) y m =
      ∑ i, ((x i : ℝ) : ℂ) • adjointTerm L (a i) y m := by
  simp only [adjointTerm, sum_inner, inner_smul_left, Complex.conj_ofReal, Finset.mul_sum,
    map_sum, map_mul, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ring

theorem crossCoeff_combo {ι : Type*} [Fintype ι] (L : Lengths) (s : Finset Mode) (z : Coeff)
    (b : ι → Coeff) (x : ι → ℝ) (k : Mode) :
    crossCoeff L s z (combo b x) k = ∑ i, ((x i : ℝ) : ℂ) • crossCoeff L s z (b i) k := by
  simp only [crossCoeff, term_combo, Finset.smul_sum, smul_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_add_distrib]
  congr 1
  exact adjointTerm_sum L (fun i => b i (k + m)) x (z m) m

theorem quadratic_crossGram {ι : Type*} [Fintype ι] (L : Lengths) (N : ℝ) (s P : Finset Mode)
    (z : Coeff) (b : ι → Coeff) (x : ι → ℝ) :
    x ⬝ᵥ (crossGram L N s P z b *ᵥ x) =
      (1 / 4) * ∑ k ∈ crossColumns L N P s, ‖crossCoeff L s z (combo b x) k‖ ^ 2 := by
  have expand : ∀ k, ‖crossCoeff L s z (combo b x) k‖ ^ 2 = ∑ i, ∑ j, x i * x j *
      (inner ℂ (crossCoeff L s z (b i) k) (crossCoeff L s z (b j) k)).re := fun k => by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), crossCoeff_combo]
    exact re_inner_sum_sum _ _ x x
  rw [quadratic_eq]
  simp only [expand]
  rw [sum_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [crossGram, Matrix.of_apply]
  ring

/-- Cauchy-Schwarz for the cross term against the energy of the high field. -/
theorem cross_lower {L : Lengths} {N : ℝ} {s P : Finset Mode} {z u v : Coeff} (hv : InE v) :
    -(2 * (√((1 / 4) * ∑ k ∈ crossColumns L N P s, ‖crossCoeff L s z u k‖ ^ 2) *
      √(energy v))) ≤
      ∑ k ∈ crossColumns L N P s, (inner ℂ (v k) (crossCoeff L s z u k)).re := by
  set T := crossColumns L N P s
  set S := ∑ k ∈ T, ‖crossCoeff L s z u k‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have quarter : √((1 / 4) * S) = √S / 2 := by
    rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  have restrict : ∑ k ∈ T, ‖v k‖ ^ 2 ≤ energy v :=
    Summable.sum_le_tsum T (fun _ _ => by positivity) hv
  have cs : ∑ k ∈ T, ‖v k‖ * ‖crossCoeff L s z u k‖ ≤ √(energy v) * √S :=
    (Real.sum_mul_le_sqrt_mul_sqrt T _ _).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt restrict) (Real.sqrt_nonneg _))
  have termwise : -(∑ k ∈ T, ‖v k‖ * ‖crossCoeff L s z u k‖) ≤
      ∑ k ∈ T, (inner ℂ (v k) (crossCoeff L s z u k)).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := (Complex.abs_re_le_norm (inner ℂ (v k) (crossCoeff L s z u k))).trans
      (norm_inner_le_norm (v k) (crossCoeff L s z u k))
    linarith [neg_abs_le (inner ℂ (v k) (crossCoeff L s z u k)).re]
  rw [quarter]
  nlinarith

/-! ### Coercivity from the Schur matrix -/

/-- Coercivity of the energy form from a finite Schur certificate. The centre `z` is
solenoidal and supported on the finite set `s` with `H₀(z) ≤ Hs`; the cutoff `N` and the tail
level `d ≤ ν N² - Hs/2` satisfy `α < d`; `b` is a family of fields supported on the finite
set `P` whose real combinations exhaust the admissible fields with no mode above `N`. If
`H_P - α G_P - (d - α)⁻¹ F Fᵀ` is positive semidefinite, with `H_P = lowMatrix`,
`G_P = lowGram` and `F Fᵀ = crossGram` (columns `crossCoeff / 2` on `crossColumns`), then
`energyForm ν z w ≥ α energy w` for every admissible `w`. -/
theorem coercive_of_schur {ι : Type*} [Fintype ι] {ν N Hs d α : ℝ} {L : Lengths}
    {Λ : AddSubgroup Mode} {z : Coeff} {s P : Finset Mode} (b : ι → Coeff)
    (viscosity : 0 ≤ ν) (cutoff : 0 ≤ N) (centre : FiniteSupport s z)
    (solenoidal : Solenoidal L z) (bound : H 0 L z ≤ Hs) (tail : d ≤ ν * N ^ 2 - Hs / 2)
    (gap : α < d) (basis : ∀ i, FiniteSupport P (b i))
    (span : ∀ u, Admissible Λ L u → (∀ l, N < ‖kappa L l‖ → u l = 0) → ∃ x, u = combo b x)
    (schur : (lowMatrix ν L z b - α • lowGram b -
      (d - α)⁻¹ • crossGram L N s P z b).PosSemidef) :
    Coercive ν L Λ z α := by
  rintro w ⟨supp, real, mean, sol, hE, hD⟩
  set u := lowPart L N w with u_def
  set v := highPart L N w with v_def
  have huE : InE u := hE.lowPart
  have hvE : InE v := hE.highPart
  obtain ⟨x, hx⟩ := span u ⟨supported_lowPart supp, isReal_lowPart real, meanZero_lowPart mean,
    solenoidal_lowPart sol, huE, hD.lowPart⟩ fun l hl => lowPart_high hl
  have huP : FiniteSupport P u := hx ▸ combo_finiteSupport basis x
  have split : energyForm ν L z w = (ν * enstrophy L u + strain L z u) +
      (strainPair L z u v + strainPair L z v u) + (ν * enstrophy L v + strain L z v) := by
    have hw : strain L z w = strain L z (u + v) :=
      congrArg (strain L z) (lowPart_add_highPart L N w).symm
    rw [energyForm, enstrophy_split hD, hw, strain_add centre huE hvE]
    ring
  have highBound : d * energy v ≤ ν * enstrophy L v + strain L z v := by
    have h1 := enstrophy_highPart viscosity cutoff hE hD
    have h2 := strain_le centre solenoidal (isReal_highPart real) hvE
    have h3 : H 0 L z / 2 * energy v ≤ Hs / 2 * energy v :=
      mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg v)
    have h4 : d * energy v ≤ (ν * N ^ 2 - Hs / 2) * energy v :=
      mul_le_mul_of_nonneg_right tail (energy_nonneg v)
    have h5 := neg_abs_le (strain L z v)
    rw [← v_def] at h1
    linarith
  have cross := cross_eq (L := L) (N := N) (v := v) centre huP
    (fun k hk => highPart_low (w := w) hk)
  have lower := cross_lower (L := L) (N := N) (s := s) (P := P) (z := z) (u := u) hvE
  have quadM := quadratic_lowMatrix (ν := ν) (L := L) centre basis x
  have quadG := energy_combo basis x
  have quadC := quadratic_crossGram L N s P z b x
  rw [← hx] at quadM quadG quadC
  have psd := schur.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at psd
  rw [sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, quadM, ← quadG] at psd
  have result := schur_scalar (A := ν * enstrophy L u + strain L z u) (G := energy u)
    (X := strainPair L z u v + strainPair L z v u) gap
    (V := x ⬝ᵥ (crossGram L N s P z b *ᵥ x)) (by rw [quadC]; positivity) (energy_nonneg v)
    (by linarith) (by rw [quadC, cross]; exact lower) highBound
  rw [energy_split (N := N) hE, split]
  exact result

end Navier.Stokes3Analytic.Energy

/-- info: 'Navier.Stokes3Analytic.Energy.energy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.energy_nonneg

/-- info: 'Navier.Stokes3Analytic.Energy.two_mul_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.two_mul_le_sq

/-- info: 'Navier.Stokes3Analytic.Energy.H_zero_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.H_zero_eq_sum

/-- info: 'Navier.Stokes3Analytic.Energy.summable_norm_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.summable_norm_mul

/-- info: 'Navier.Stokes3Analytic.Energy.tsum_norm_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.tsum_norm_mul_le

/-- info: 'Navier.Stokes3Analytic.Energy.term_eq_zero_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.term_eq_zero_of

/-- info: 'Navier.Stokes3Analytic.Energy.norm_pairTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.norm_pairTerm_le

/-- info: 'Navier.Stokes3Analytic.Energy.summable_pairTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.summable_pairTerm

/-- info: 'Navier.Stokes3Analytic.Energy.convolve_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.convolve_eq_sum

/-- info: 'Navier.Stokes3Analytic.Energy.strainPair_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.strainPair_eq_sum

/-- info: 'Navier.Stokes3Analytic.Energy.norm_sym_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.norm_sym_le

/-- info: 'Navier.Stokes3Analytic.Energy.inner_conjVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.inner_conjVec

/-- info: 'Navier.Stokes3Analytic.Energy.norm_conjVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.norm_conjVec

/-- info: 'Navier.Stokes3Analytic.Energy.inner_kappaC_conjVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.inner_kappaC_conjVec

/-- info: 'Navier.Stokes3Analytic.Energy.inner_of_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.inner_of_isReal

/-- info: 'Navier.Stokes3Analytic.Energy.pairTerm_of_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.pairTerm_of_isReal

/-- info: 'Navier.Stokes3Analytic.Energy.abs_tsum_pairTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.abs_tsum_pairTerm_le

/-- info: 'Navier.Stokes3Analytic.Energy.strain_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.strain_le

/-- info: 'Navier.Stokes3Analytic.Energy.FiniteSupport.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.FiniteSupport.mono

/-- info: 'Navier.Stokes3Analytic.Energy.FiniteSupport.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.FiniteSupport.sub

/-- info: 'Navier.Stokes3Analytic.Energy.solenoidal_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.solenoidal_sub

/-- info: 'Navier.Stokes3Analytic.Energy.pairTerm_sub_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.pairTerm_sub_centre

/-- info: 'Navier.Stokes3Analytic.Energy.strainPair_sub_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.strainPair_sub_centre

/-- info: 'Navier.Stokes3Analytic.Energy.energyForm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.energyForm_sub_le

/-- info: 'Navier.Stokes3Analytic.Energy.strain_eq_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.strain_eq_B

/-- info: 'Navier.Stokes3Analytic.Energy.quadratic_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.quadratic_eq

/-- info: 'Navier.Stokes3Analytic.Energy.quadratic_gram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.quadratic_gram

/-- info: 'Navier.Stokes3Analytic.Energy.schur_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.schur_scalar

/-- info: 'Navier.Stokes3Analytic.Energy.schur_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.schur_completion

/-- info: 'Navier.Stokes3Analytic.Energy.schur_completion_of_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.schur_completion_of_posSemidef

/-- info: 'Navier.Stokes3Analytic.Energy.schur_completion_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.schur_completion_inner

/-- info: 'Navier.Stokes3Analytic.Energy.gram_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.gram_transpose

/-- info: 'Navier.Stokes3Analytic.Energy.gram_eq_of_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.gram_eq_of_coords

/-- info: 'Navier.Stokes3Analytic.Energy.lowPart_add_highPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.lowPart_add_highPart

/-- info: 'Navier.Stokes3Analytic.Energy.norm_sq_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.norm_sq_split

/-- info: 'Navier.Stokes3Analytic.Energy.norm_lowPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.norm_lowPart_le

/-- info: 'Navier.Stokes3Analytic.Energy.norm_highPart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.norm_highPart_le

/-- info: 'Navier.Stokes3Analytic.Energy.InE.lowPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.InE.lowPart

/-- info: 'Navier.Stokes3Analytic.Energy.InE.highPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.InE.highPart

/-- info: 'Navier.Stokes3Analytic.Energy.InD.lowPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.InD.lowPart

/-- info: 'Navier.Stokes3Analytic.Energy.InD.highPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.InD.highPart

/-- info: 'Navier.Stokes3Analytic.Energy.energy_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.energy_split

/-- info: 'Navier.Stokes3Analytic.Energy.enstrophy_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.enstrophy_split

/-- info: 'Navier.Stokes3Analytic.Energy.norm_kappa_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.norm_kappa_neg

/-- info: 'Navier.Stokes3Analytic.Energy.isReal_lowPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.isReal_lowPart

/-- info: 'Navier.Stokes3Analytic.Energy.isReal_highPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.isReal_highPart

/-- info: 'Navier.Stokes3Analytic.Energy.solenoidal_lowPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.solenoidal_lowPart

/-- info: 'Navier.Stokes3Analytic.Energy.solenoidal_highPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.solenoidal_highPart

/-- info: 'Navier.Stokes3Analytic.Energy.supported_lowPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.supported_lowPart

/-- info: 'Navier.Stokes3Analytic.Energy.meanZero_lowPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.meanZero_lowPart

/-- info: 'Navier.Stokes3Analytic.Energy.highPart_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.highPart_low

/-- info: 'Navier.Stokes3Analytic.Energy.lowPart_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.lowPart_high

/-- info: 'Navier.Stokes3Analytic.Energy.enstrophy_highPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.enstrophy_highPart

/-- info: 'Navier.Stokes3Analytic.Energy.term_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.term_add_left

/-- info: 'Navier.Stokes3Analytic.Energy.InE.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.InE.add

/-- info: 'Navier.Stokes3Analytic.Energy.strainPair_add_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.strainPair_add_left

/-- info: 'Navier.Stokes3Analytic.Energy.strainPair_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.strainPair_add_right

/-- info: 'Navier.Stokes3Analytic.Energy.strain_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.strain_add

/-- info: 'Navier.Stokes3Analytic.Energy.combo_finiteSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.combo_finiteSupport

/-- info: 'Navier.Stokes3Analytic.Energy.re_inner_sum_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.re_inner_sum_sum

/-- info: 'Navier.Stokes3Analytic.Energy.term_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.term_combo

/-- info: 'Navier.Stokes3Analytic.Energy.sum_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.sum_expand

/-- info: 'Navier.Stokes3Analytic.Energy.energyPair_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.energyPair_eq_sum

/-- info: 'Navier.Stokes3Analytic.Energy.enstrophyPair_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.enstrophyPair_eq_sum

/-- info: 'Navier.Stokes3Analytic.Energy.energy_eq_energyPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.energy_eq_energyPair

/-- info: 'Navier.Stokes3Analytic.Energy.enstrophy_eq_enstrophyPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.enstrophy_eq_enstrophyPair

/-- info: 'Navier.Stokes3Analytic.Energy.strainPair_eq_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.strainPair_eq_finite

/-- info: 'Navier.Stokes3Analytic.Energy.energy_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.energy_combo

/-- info: 'Navier.Stokes3Analytic.Energy.enstrophy_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.enstrophy_combo

/-- info: 'Navier.Stokes3Analytic.Energy.pairTerm_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.pairTerm_combo

/-- info: 'Navier.Stokes3Analytic.Energy.strain_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.strain_combo

/-- info: 'Navier.Stokes3Analytic.Energy.quadratic_lowMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.quadratic_lowMatrix

/-- info: 'Navier.Stokes3Analytic.Energy.pairTerm_eq_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.pairTerm_eq_adjoint

/-- info: 'Navier.Stokes3Analytic.Energy.adjointTerm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.adjointTerm_zero

/-- info: 'Navier.Stokes3Analytic.Energy.term_zero_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.term_zero_input

/-- info: 'Navier.Stokes3Analytic.Energy.mem_crossSupport_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.mem_crossSupport_add

/-- info: 'Navier.Stokes3Analytic.Energy.mem_crossSupport_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.mem_crossSupport_sub

/-- info: 'Navier.Stokes3Analytic.Energy.mem_crossColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.mem_crossColumns

/-- info: 'Navier.Stokes3Analytic.Energy.off_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.off_columns

/-- info: 'Navier.Stokes3Analytic.Energy.cross_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.cross_eq

/-- info: 'Navier.Stokes3Analytic.Energy.adjointTerm_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.adjointTerm_sum

/-- info: 'Navier.Stokes3Analytic.Energy.crossCoeff_combo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.crossCoeff_combo

/-- info: 'Navier.Stokes3Analytic.Energy.quadratic_crossGram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.quadratic_crossGram

/-- info: 'Navier.Stokes3Analytic.Energy.cross_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.cross_lower

/-- info: 'Navier.Stokes3Analytic.Energy.coercive_of_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Energy.coercive_of_schur
