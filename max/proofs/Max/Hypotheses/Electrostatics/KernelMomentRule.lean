import Max.Hypotheses.Electrostatics.KernelRadialOperator

/-! # From two-shell moment equations to a rule on products -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open MeasureTheory Module

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {T : (V → ℝ) →ₗ[ℝ] (V → ℝ)} {r : ℝ} {m n D : ℕ}

/-- Physical masses, with the outer radius normalized to one.
Angular directions may repeat and zero weights contribute no support. -/
structure TwoRadius (x : κ → UnitNode V) (y : ι → UnitNode V) (w : κ → ℝ) (v : ι → ℝ)
    (r : ℝ) (D : ℕ) : Prop where
  radius : 0 < r ∧ r ≤ 1
  outer : ∀ i, 0 ≤ w i
  inner : ∀ i, 0 ≤ v i
  mass : (∑ i, w i) + (∑ i, v i) = 1
  balance : ∀ n < D, ∀ f, Band.Layer n f → evaluate x w f + r^(n+1) * evaluate y v f = 0

theorem Multipliers.apply (layers : Multipliers T r D)
    (one : ∀ z : UnitNode V, T 1 z.val = 1) (hn : n ≤ D) {f : V → ℝ}
    (hf : HarmonicLayer n f) (z : UnitNode V) : T f z.val = r^n * f z.val := by
  cases n with
  | zero =>
    change f ∈ space V 0 at hf
    rw [space, pow_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hf
    simp [Algebra.algebraMap_eq_smul_one, one]
  | succ n => exact layers n hn _ hf z

/-- Test the extension of each whole boundary polynomial using area-orthogonal layers. -/
theorem TwoRadius.rule (mom : TwoRadius x y w v r D) (dim : finrank ℝ V = 3)
    (one : ∀ z : UnitNode V, T 1 z.val = 1) (layers : Multipliers T r D) :
    Rule x y w v T D := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  haveI : NeZero (volume : Measure V).toSphere := ⟨Measure.toSphere_ne_zero _⟩
  have exact_layer {n : ℕ} (f : V → ℝ) (hf : HarmonicLayer n f) (hn : n ≤ D) :
      evaluate x w f + evaluate y v (T f) = ⨍ z, f z.val ∂(volume : Measure V).toSphere := by
    cases n with
    | zero =>
      change f ∈ space V 0 at hf
      rw [space, pow_zero] at hf
      obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hf
      simp only [Algebra.algebraMap_eq_smul_one, evaluate, map_smul, Pi.smul_apply,
        smul_eq_mul, one, Pi.one_apply, mul_one, ← Finset.sum_mul, ← add_mul,
        mom.mass, one_mul, average_const]
    | succ n =>
      change Band.Layer n f at hf
      have zero : (⨍ z, f z.val ∂(volume : Measure V).toSphere) = 0 := by
        simpa [Band.pair] using hf.2 (fun _ => 1) (const_mem 1)
      rw [zero]
      refine Eq.trans ?_ (mom.balance n hn _ hf)
      unfold evaluate
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [layers n hn f hf, mul_left_comm]
  intro f hf
  obtain ⟨g, hg, sum⟩ := decompose dim hf
  let G (i : Fin (D+1)) := restrict (mono (Nat.le_of_lt_succ i.isLt) (hg i).mem)
  have eq : ∑ i, G i = restrict hf := by
    apply Subtype.ext
    funext z
    rw [Submodule.coe_sum, Finset.sum_apply]
    change ∑ i, g i z.val = f z.val
    rw [← Finset.sum_apply, sum]
  change _ = areaMoment V D (restrict hf)
  rw [← eq, map_sum]
  have each (i : Fin (D+1)) : evaluate x w (g i) + evaluate y v (T (g i)) = areaMoment V D (G i) :=
    exact_layer _ (hg i) (Nat.le_of_lt_succ i.isLt)
  rw [← Finset.sum_congr rfl (fun i _ => each i), Finset.sum_add_distrib]
  unfold evaluate
  congr 1
  · rw [Finset.sum_comm (f := fun i j => w j * g i (x j).val)]
    simp only [← Finset.mul_sum, ← Finset.sum_apply, sum]
  · rw [Finset.sum_comm (f := fun i j => v j * T (g i) (y j).val)]
    simp only [← Finset.mul_sum, ← Finset.sum_apply, ← map_sum, sum]

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
