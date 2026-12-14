import Max.Hypotheses.Electrostatics.KernelLatitudeShape
import Max.Hypotheses.Electrostatics.KernelLatitudeCrossing
import Max.Hypotheses.Electrostatics.KernelLatitudeCrossingLayers

/-! # From circular Poisson moments to zonal exclusion

The scalar kernel assumptions only concern the inner radius and latitude.
The outer residual identity follows from the two-shell balance equations.
No longitude moment is used.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false
noncomputable section

open Polynomial Module MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r c : ℝ} {D N j : ℕ} {a : UnitNode V} {B W : ℝ → ℝ}

namespace Latitude

/-- Normalization and finite harmonic reproduction for the circular average
of the Poisson kernel. The interval integral uses unnormalized length. -/
structure PoissonMoments (a : UnitNode V) (B : ℝ → ℝ) (r c : ℝ) (N : ℕ) : Prop where
  cont : ContinuousOn B (Set.Icc (-1) 1)
  mass : (∫ t in (-1 : ℝ)..1, B t) = 2
  reproduce : ∀ n < N, ∀ p : ℝ[X], p.natDegree ≤ n + 1 →
    Band.Layer n (fun z => p.eval ⟪a.val, z⟫) →
    (∫ t in (-1 : ℝ)..1, p.eval t * B t) = 2 * r^(n+1) * p.eval c

theorem PoissonMoments.mono (kernel : PoissonMoments a B r c D) (budget : N ≤ D) :
    PoissonMoments a B r c N :=
  ⟨kernel.cont, kernel.mass, fun n hn => kernel.reproduce n (hn.trans_le budget)⟩

/-- Triangular elimination with a fixed monic test in each positive degree. -/
theorem monic_ext (basis : ℕ → ℝ[X])
    (monic : ∀ n, (basis n).natDegree ≤ n+1 ∧ (basis n).coeff (n+1) = 1)
    {F G : ℝ[X] →ₗ[ℝ] ℝ} (one : F 1 = G 1)
    (layer : ∀ n < N, F (basis n) = G (basis n))
    (p : ℝ[X]) (deg : p.natDegree ≤ N) : F p = G p := by
  induction N generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg),
      ← mul_one (C (p.coeff 0)), ← smul_eq_C_mul,
      map_smul, map_smul, one]
  | succ n ih =>
    let q := basis n
    obtain ⟨dq, lead⟩ := monic n
    let b := p.coeff (n+1)
    have eq := layer n (by omega)
    have lower : (p - C b * q).natDegree ≤ n := by
      have hi := (natDegree_sub_le p (C b * q)).trans
        (max_le deg ((natDegree_C_mul_le b q).trans dq))
      exact natDegree_le_pred hi (by rw [coeff_sub, coeff_C_mul, lead, mul_one]; exact sub_self _)
    have step := ih (fun i hi => layer i (by omega)) _ lower
    rw [← smul_eq_C_mul, map_sub, map_sub, map_smul, map_smul, eq] at step
    exact sub_left_inj.mp step

/-- Equality on constants and positive height layers determines the entire
functional up to the same degree. -/
theorem moments_ext (dim : finrank ℝ V = 3) (a : UnitNode V)
    {F G : ℝ[X] →ₗ[ℝ] ℝ} (one : F 1 = G 1)
    (layer : ∀ n < N, ∀ p : ℝ[X], p.natDegree ≤ n + 1 →
      Band.Layer n (fun z => p.eval ⟪a.val, z⟫) → (∫ t in (-1 : ℝ)..1, p.eval t) = 0 →
      F p = G p) (p : ℝ[X]) (deg : p.natDegree ≤ N) : F p = G p := by
  choose basis spec using exists_monic_layer dim a
  exact monic_ext basis (fun n => ⟨(spec n).1, (spec n).2.1⟩) one
    (fun n hn => layer n hn _ (spec n).1 (spec n).2.2.1 (spec n).2.2.2) p deg

def integralMoment (W : ℝ → ℝ) (hw : ContinuousOn W (Set.Icc (-1) 1)) :
    ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ t in (-1 : ℝ)..1, p.eval t * W t
  map_add' p q := by
    simp only [eval_add, add_mul]
    apply intervalIntegral.integral_add
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact p.continuousOn.mul hw
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact q.continuousOn.mul hw
  map_smul' b p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc,
      intervalIntegral.integral_const_mul]

private def sampleMoment (a : UnitNode V) (x : κ → UnitNode V) (w : κ → ℝ) :
    ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := 2 * evaluate x w (fun z => p.eval ⟪a.val, z⟫)
  map_add' p q := by simp [evaluate, mul_add, Finset.sum_add_distrib]
  map_smul' b p := by
    simp only [evaluate, eval_smul, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm b, Finset.mul_sum _ _ b]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end Latitude

open Latitude

/-- Every height test through the given cutoff has the residual integral
prescribed by the inner mass alone. -/
theorem TwoRadius.latitude_residual (mom : TwoRadius x y w v r D)
    (dim : finrank ℝ V = 3) (budget : N ≤ D)
    (inner : ∀ z ∈ Band.support y v, ⟪a.val, z.val⟫ = c)
    (kernel : PoissonMoments a B r c N)
    (p : ℝ[X]) (deg : p.natDegree ≤ N) :
    (∫ t in (-1 : ℝ)..1, p.eval t * (1 - (∑ i, v i) * B t)) =
      2 * evaluate x w (fun z => p.eval ⟪a.val, z⟫) := by
  let β := ∑ i, v i
  let W := fun t => 1 - β * B t
  have hw : ContinuousOn W (Set.Icc (-1) 1) := continuousOn_const.sub (kernel.cont.const_mul β)
  have hB : ContinuousOn B (Set.uIcc (-1) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact kernel.cont
  refine moments_ext dim a (F := integralMoment W hw) (G := sampleMoment a x w) ?_ ?_ p deg
  · change (∫ t in (-1 : ℝ)..1, eval t (1 : ℝ[X]) * (1 - β * B t)) =
      2 * evaluate x w (fun z => eval ⟪a.val, z⟫ (1 : ℝ[X]))
    simp only [eval_one, one_mul, evaluate, mul_one]
    rw [intervalIntegral.integral_sub (continuousOn_const.intervalIntegrable)
      ((hB.const_mul β).intervalIntegrable), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, kernel.mass, smul_eq_mul]
    dsimp only [β]
    linarith [mom.mass]
  · intro n hn q dq hq avg
    change (∫ t in (-1 : ℝ)..1, q.eval t * (1 - β * B t)) =
      2 * evaluate x w (fun z => q.eval ⟪a.val, z⟫)
    have iden (t : ℝ) : q.eval t * (1 - β * B t) = q.eval t - β * (q.eval t * B t) := by ring
    simp only [iden]
    rw [intervalIntegral.integral_sub (f := fun t => q.eval t)
      (g := fun t => β * (q.eval t * B t)) q.continuousOn.intervalIntegrable
      (((q.continuousOn.mul hB).const_mul β).intervalIntegrable),
      intervalIntegral.integral_const_mul, avg, kernel.reproduce n hn q dq hq]
    have bal := mom.balance n (hn.trans_le budget) _ hq
    rw [evaluate_eq mom.inner inner (fun t => q.eval t)] at bal
    dsimp only [β]
    linear_combination -2 * bal

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- A signed latitude density whose negative set is an interval cannot
represent the moments through degree `2*j+2` of a positive outer rule
annihilated by a nonzero height polynomial through degree `j`. -/
theorem Latitude.zonal_eq_zero_of_residual
    (hw : ∀ i, 0 ≤ w i) (mass : 0 < ∑ i, w i)
    (cont : ContinuousOn W (Set.Icc (-1) 1))
    (shape : Set.OrdConnected {t : ℝ | t ∈ Set.Icc (-1) 1 ∧ W t < 0})
    (moments : ∀ f : ℝ[X], f.natDegree ≤ 2*j+2 →
      (∫ t in (-1 : ℝ)..1, f.eval t * W t) =
        2 * evaluate x w (fun z => f.eval ⟪a.val, z⟫))
    {p : ℝ[X]} (deg : p.natDegree ≤ j)
    (outer : ∀ z ∈ Band.support x w, p.eval ⟪a.val, z.val⟫ = 0) : p = 0 := by
  have total := moments 1 (by simp)
  simp only [eval_one, one_mul, evaluate, mul_one] at total
  have ne := exists_ne_of_integral_ne (W := W) (total.trans_ne (by positivity))
  refine mode_eq_zero cont ne shape (l := 0) (j := j) (by simpa) ?_
  intro q dq
  have bound : (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
  have zero : evaluate x w (fun z => (p * q).eval ⟪a.val, z⟫) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rcases (hw i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    simp only [eval_mul, outer _ (active_node x hw h), zero_mul, mul_zero]
  have eq := moments (p * q) (by omega)
  rw [zero, mul_zero] at eq
  simpa only [eval_mul, pow_zero, mul_one] using eq

/-- Zonal exclusion at the exact two-degree margin. Only a single
strict superlevel of the kernel is tested, at the actual inner mass threshold. -/
theorem TwoRadius.no_zonal_annihilator (mom : TwoRadius x y w v r D)
    (dim : finrank ℝ V = 3) (budget : 2*j+2 ≤ D)
    (outerMass : 0 < ∑ i, w i) (innerMass : 0 < ∑ i, v i)
    (inner : ∀ z ∈ Band.support y v, ⟪a.val, z.val⟫ = c)
    (kernel : PoissonMoments a B r c (2*j+2))
    (shape : Set.OrdConnected {t : ℝ | t ∈ Set.Icc (-1) 1 ∧ 1 / (∑ i, v i) < B t})
    {p : ℝ[X]} (nonzero : p ≠ 0) (deg : p.natDegree ≤ j)
    (outer : ∀ z ∈ Band.support x w, p.eval ⟪a.val, z.val⟫ = 0) : False :=
  nonzero (zonal_eq_zero_of_residual mom.outer outerMass
    (continuousOn_const.sub (kernel.cont.const_mul _)) (residual_interval innerMass shape)
    (mom.latitude_residual dim budget inner kernel) deg outer)

/-- The differential equations suffice for all inner masses at this radius.
Any finite cover of the active outer heights needs at least j+1 levels. -/
theorem TwoRadius.outer_latitudes_bound (mom : TwoRadius x y w v r D)
    (dim : finrank ℝ V = 3) (budget : 2*j+2 ≤ D)
    (outerMass : 0 < ∑ i, w i) (innerMass : 0 < ∑ i, v i)
    (inner : ∀ z ∈ Band.support y v, ⟪a.val, z.val⟫ = c)
    (hr : r < 1) (hc : 0 < c) (hc' : c < 1)
    (kernel : PoissonMoments a B r c (2*j+2)) {J K : ℝ → ℝ}
    (eqs : Shape.CircleEquations (1+r^2) (2*r) c B J K)
    (s : Finset ℝ) (cover : ∀ z ∈ Band.support x w, ⟪a.val, z.val⟫ ∈ s) :
    j < s.card := by
  have shape := Shape.ordConnected_of_moments (by linarith [mom.radius.1])
    (by nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]) hc hc' kernel.cont eqs (1 / ∑ i, v i)
  by_contra! low
  refine mom.no_zonal_annihilator dim budget outerMass innerMass inner kernel shape
    (monic_prod_X_sub_C (fun t => t) s).ne_zero ?_ ?_
  · exact (natDegree_prod_le _ _).trans (by simpa)
  · intro z hz
    rw [eval_prod]
    exact Finset.prod_eq_zero (cover z hz) (by simp)

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
