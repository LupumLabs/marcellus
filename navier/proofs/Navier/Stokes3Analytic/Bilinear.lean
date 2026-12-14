import Navier.Stokes3Analytic.Class

/-! Algebraic bilinear estimate in the analytic class.

`B a b` is the Leray projection of the advection coefficient
`∑_m i (kappa m · a (l - m)) b m` of `(a · ∇) b`. With
finite weighted norm of `a` and finite first weighted moment `H` of `b`, every inner sum
converges absolutely and `‖B a b‖_ρ ≤ ‖a‖_ρ H_ρ(b)`. Finiteness of `H_ρ(b)` is a hypothesis;
it is not a consequence of membership in `X_ρ`. No time integral appears here. -/

namespace Navier.Stokes3Analytic.Bilinear

/-- The wave vector with complex components. -/
noncomputable def kappaC (L : Lengths) (l : Mode) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => ((kappa L l i : ℝ) : ℂ)

theorem norm_kappaC (L : Lengths) (l : Mode) : ‖kappaC L l‖ = ‖kappa L l‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [kappaC]

/-- The bilinear pairing `kappa m · v`, without conjugation. -/
noncomputable def dot (L : Lengths) (m : Mode) (v : EuclideanSpace ℂ (Fin 3)) : ℂ :=
  ∑ i, ((kappa L m i : ℝ) : ℂ) * v i

/-- Since `kappa` is real, the pairing is the Hermitian inner product with `kappaC`. -/
theorem dot_eq_inner (L : Lengths) (m : Mode) (v : EuclideanSpace ℂ (Fin 3)) :
    dot L m v = inner ℂ (kappaC L m) v := by
  simp [dot, kappaC, PiLp.inner_apply, mul_comm]

theorem norm_dot_le (L : Lengths) (m : Mode) (v : EuclideanSpace ℂ (Fin 3)) :
    ‖dot L m v‖ ≤ ‖kappa L m‖ * ‖v‖ := by
  rw [dot_eq_inner, ← norm_kappaC]
  exact norm_inner_le_norm _ _

/-- Leray projector at mode `l`: zero at the mean mode, otherwise removal of the component
along `kappa l`. -/
noncomputable def leray (L : Lengths) (l : Mode) (v : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  if l = 0 then 0 else v - (inner ℂ (kappaC L l) v / ((‖kappaC L l‖ ^ 2 : ℝ) : ℂ)) • kappaC L l

theorem leray_eq_starProjection (L : Lengths) {l : Mode} (nonzero : l ≠ 0)
    (v : EuclideanSpace ℂ (Fin 3)) :
    leray L l v = (ℂ ∙ kappaC L l)ᗮ.starProjection v := by
  rw [leray, if_neg nonzero, Submodule.starProjection_orthogonal]
  show _ = v - (ℂ ∙ kappaC L l).starProjection v
  rw [Submodule.starProjection_singleton]
  rfl

/-- The Leray projector does not increase the Euclidean norm. -/
theorem norm_leray_le (L : Lengths) (l : Mode) (v : EuclideanSpace ℂ (Fin 3)) :
    ‖leray L l v‖ ≤ ‖v‖ := by
  by_cases zero : l = 0
  · simp [leray, zero]
  · rw [leray_eq_starProjection L zero]
    exact Submodule.norm_starProjection_apply_le _ v

/-- The summand `i (kappa m · a (l - m)) b m` of the advection coefficient. -/
noncomputable def term (L : Lengths) (a b : Coeff) (l m : Mode) : EuclideanSpace ℂ (Fin 3) :=
  Complex.I • (dot L m (a (l - m)) • b m)

/-- The coefficient `∑_m i (kappa m · a (l - m)) b m` of `(a · ∇) b` at output mode `l`. -/
noncomputable def convolve (L : Lengths) (a b : Coeff) (l : Mode) : EuclideanSpace ℂ (Fin 3) :=
  ∑' m, term L a b l m

/-- The projected bilinear term. -/
noncomputable def B (L : Lengths) (a b : Coeff) : Coeff := fun l => leray L l (convolve L a b l)

theorem norm_term_le (L : Lengths) (a b : Coeff) (l m : Mode) :
    ‖term L a b l m‖ ≤ ‖kappa L m‖ * ‖a (l - m)‖ * ‖b m‖ := by
  rw [term, norm_smul, Complex.norm_I, one_mul, norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_dot_le L m _) (norm_nonneg _)

/-- Reindexing `(l, m) ↦ (l - m, m)` of the double sum. -/
def shear : Mode × Mode ≃ Mode × Mode where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The bilinear estimate: absolute convergence of every inner sum, membership of `B a b`,
and `‖B a b‖_ρ ≤ ‖a‖_ρ H_ρ(b)` under the hypothesis that `H_ρ(b)` is finite. -/
theorem bilinear_estimate {ρ : ℝ} {L : Lengths} {a b : Coeff} (radius : 0 ≤ ρ)
    (finite : InX ρ L a) (moment : InH ρ L b) :
    (∀ l, Summable fun m => ‖term L a b l m‖) ∧ InX ρ L (B L a b) ∧
      normRho ρ L (B L a b) ≤ normRho ρ L a * H ρ L b := by
  set f : Mode → ℝ := fun p => weight ρ L p * ‖a p‖ with f_def
  set g : Mode → ℝ := fun m => weight ρ L m * ‖kappa L m‖ * ‖b m‖ with g_def
  set G : Mode × Mode → ℝ := fun p => f p.1 * g p.2 with G_def
  have f_nonneg : 0 ≤ f := fun p => term_nonneg ρ L a p
  have g_nonneg : 0 ≤ g := fun m =>
    mul_nonneg (mul_nonneg (weight_pos ρ L m).le (norm_nonneg _)) (norm_nonneg _)
  have G_summable : Summable G := Summable.mul_of_nonneg finite moment f_nonneg g_nonneg
  have G_sum : ∑' p, G p = normRho ρ L a * H ρ L b :=
    (Summable.tsum_mul_tsum finite moment G_summable).symm
  set F : Mode × Mode → ℝ := G ∘ shear with F_def
  have F_summable : Summable F := shear.summable_iff.mpr G_summable
  have F_sum : ∑' p, F p = ∑' p, G p := shear.tsum_eq G
  have term_le : ∀ l m, weight ρ L l * ‖term L a b l m‖ ≤ F (l, m) := by
    intro l m
    have split : weight ρ L l ≤ weight ρ L (l - m) * weight ρ L m := by
      have := weight_add_le radius L (l - m) m
      rwa [sub_add_cancel] at this
    have product : F (l, m) =
        weight ρ L (l - m) * weight ρ L m * (‖kappa L m‖ * ‖a (l - m)‖ * ‖b m‖) := by
      simp only [F_def, G_def, f_def, g_def, Function.comp_apply, shear, Equiv.coe_fn_mk]
      ring
    rw [product]
    exact mul_le_mul split (norm_term_le L a b l m) (norm_nonneg _)
      (mul_nonneg (weight_pos ρ L _).le (weight_pos ρ L _).le)
  have inner : ∀ l, Summable fun m => ‖term L a b l m‖ := fun l =>
    (F_summable.prod_factor l).of_nonneg_of_le (fun _ => norm_nonneg _) fun m =>
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_weight radius L l)).trans (term_le l m)
  have mode_le : ∀ l, weight ρ L l * ‖B L a b l‖ ≤ ∑' m, F (l, m) := by
    intro l
    calc weight ρ L l * ‖B L a b l‖
        ≤ weight ρ L l * ∑' m, ‖term L a b l m‖ :=
          mul_le_mul_of_nonneg_left ((norm_leray_le L l _).trans
            (norm_tsum_le_tsum_norm (inner l))) (weight_pos ρ L l).le
      _ = ∑' m, weight ρ L l * ‖term L a b l m‖ := tsum_mul_left.symm
      _ ≤ ∑' m, F (l, m) :=
          Summable.tsum_le_tsum (term_le l) ((inner l).mul_left _) (F_summable.prod_factor l)
  have membership : InX ρ L (B L a b) :=
    F_summable.prod.of_nonneg_of_le (term_nonneg ρ L _) mode_le
  refine ⟨inner, membership, ?_⟩
  calc normRho ρ L (B L a b) ≤ ∑' l, ∑' m, F (l, m) :=
        Summable.tsum_le_tsum mode_le membership F_summable.prod
    _ = normRho ρ L a * H ρ L b := by rw [← F_summable.tsum_prod, F_sum, G_sum]

/-- Under solenoidality of `a`, the input wave vector may be replaced by the output one. -/
theorem dot_output_frequency {L : Lengths} {a : Coeff} (solenoidal : Solenoidal L a)
    (l m : Mode) : dot L m (a (l - m)) = dot L l (a (l - m)) := by
  have split : kappa L l = kappa L (l - m) + kappa L m := by rw [← kappa_add, sub_add_cancel]
  have expand : dot L l (a (l - m)) = dot L (l - m) (a (l - m)) + dot L m (a (l - m)) := by
    simp only [dot, split, PiLp.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  rw [expand, show dot L (l - m) (a (l - m)) = 0 from solenoidal (l - m), zero_add]

/-- The mean mode of `B a b` vanishes by the Leray convention; no hypotheses. -/
theorem B_meanZero (L : Lengths) (a b : Coeff) : MeanZero (B L a b) := by
  simp [MeanZero, B, leray]

theorem dot_leray (L : Lengths) (l : Mode) (v : EuclideanSpace ℂ (Fin 3)) :
    dot L l (leray L l v) = 0 := by
  by_cases zero : l = 0
  · simp [leray, zero, dot]
  · rw [dot_eq_inner, leray_eq_starProjection L zero]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (Submodule.starProjection_apply_mem _ v)

/-- `B a b` is solenoidal for all `a`, `b`, since the Leray output is orthogonal to `kappa`. -/
theorem B_solenoidal (L : Lengths) (a b : Coeff) : Solenoidal L (B L a b) := fun l =>
  dot_leray L l _

theorem dot_neg_conj {L : Lengths} {l : Mode} {v w : EuclideanSpace ℂ (Fin 3)}
    (conjugate : ∀ i, w i = starRingEnd ℂ (v i)) :
    dot L (-l) w = -starRingEnd ℂ (dot L l v) := by
  simp only [dot, conjugate, kappa_neg, PiLp.neg_apply, map_sum, map_mul, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]

theorem leray_apply (L : Lengths) {l : Mode} (nonzero : l ≠ 0) (v : EuclideanSpace ℂ (Fin 3))
    (i : Fin 3) : leray L l v i =
      v i - dot L l v / ((‖kappa L l‖ ^ 2 : ℝ) : ℂ) * ((kappa L l i : ℝ) : ℂ) := by
  rw [leray, if_neg nonzero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, dot_eq_inner,
    norm_kappaC]
  rfl

/-- For real `kappa`, the Leray projector commutes with conjugation and mode reflection. -/
theorem leray_neg_conj (L : Lengths) {l : Mode} {v w : EuclideanSpace ℂ (Fin 3)}
    (conjugate : ∀ i, w i = starRingEnd ℂ (v i)) (i : Fin 3) :
    leray L (-l) w i = starRingEnd ℂ (leray L l v i) := by
  by_cases zero : l = 0
  · subst zero
    simp [leray]
  · rw [leray_apply L (neg_ne_zero.mpr zero), leray_apply L zero, dot_neg_conj conjugate,
      kappa_neg, norm_neg, PiLp.neg_apply, conjugate i]
    simp only [map_sub, map_mul, map_div₀, Complex.conj_ofReal, Complex.ofReal_neg]
    ring

theorem tsum_coordinate {f : Mode → EuclideanSpace ℂ (Fin 3)} (summable : Summable f)
    (i : Fin 3) : (∑' m, f m) i = ∑' m, f m i := by
  simpa using (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 3 => ℂ) i).map_tsum summable

theorem term_neg_conj {L : Lengths} {a b : Coeff} (real_a : IsReal a) (real_b : IsReal b)
    (l m : Mode) (i : Fin 3) :
    term L a b (-l) (-m) i = starRingEnd ℂ (term L a b l m i) := by
  have index : -l - -m = -(l - m) := by abel
  have conjugate : ∀ j, a (-l - -m) j = starRingEnd ℂ (a (l - m) j) := fun j => by
    rw [index]
    exact real_a (l - m) j
  simp only [term, PiLp.smul_apply, smul_eq_mul, dot_neg_conj conjugate, real_b m i, map_mul,
    Complex.conj_I]
  ring

theorem convolve_neg_conj {L : Lengths} {a b : Coeff} (real_a : IsReal a) (real_b : IsReal b)
    (summable : ∀ l, Summable fun m => term L a b l m) (l : Mode) (i : Fin 3) :
    convolve L a b (-l) i = starRingEnd ℂ (convolve L a b l i) := by
  rw [convolve, convolve, tsum_coordinate (summable (-l)), tsum_coordinate (summable l),
    Complex.conj_tsum, ← (Equiv.neg Mode).tsum_eq (fun m => term L a b (-l) m i)]
  exact tsum_congr fun m => term_neg_conj real_a real_b l m i

/-- `B a b` is real for real `a`, `b` whose inner sums converge absolutely, as supplied by
`bilinear_estimate`. -/
theorem B_isReal {L : Lengths} {a b : Coeff} (real_a : IsReal a) (real_b : IsReal b)
    (summable : ∀ l, Summable fun m => ‖term L a b l m‖) : IsReal (B L a b) := fun l i =>
  leray_neg_conj L (fun j => convolve_neg_conj real_a real_b (fun l => (summable l).of_norm) l j) i

end Navier.Stokes3Analytic.Bilinear

/-- info: 'Navier.Stokes3Analytic.Bilinear.norm_leray_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Bilinear.norm_leray_le

/-- info: 'Navier.Stokes3Analytic.Bilinear.bilinear_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Bilinear.bilinear_estimate

/-- info: 'Navier.Stokes3Analytic.Bilinear.dot_output_frequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Bilinear.dot_output_frequency

/-- info: 'Navier.Stokes3Analytic.Bilinear.B_meanZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Bilinear.B_meanZero

/-- info: 'Navier.Stokes3Analytic.Bilinear.B_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Bilinear.B_solenoidal

/-- info: 'Navier.Stokes3Analytic.Bilinear.B_isReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Bilinear.B_isReal
