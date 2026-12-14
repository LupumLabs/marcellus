import Max.Hypotheses.Electrostatics.CriticalDerivation
import Max.Hypotheses.Electrostatics.Kelvin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Hyperreal

/-! # Finitely many critical values of the Coulomb potential

A sequence of distinct real values gives a transcendental hyperreal.
Differentiate the distance equations in this field, keeping the sites and
charges constant. At equilibrium the field equation kills every such
derivative of the potential.
-/

namespace Max.Hypotheses.Electrostatics

open Filter Hyperreal Kelvin

set_option autoImplicit false
noncomputable section

local instance : Algebra ℝ ℝ* := Hyperreal.coeRingHom.toRingHom.toAlgebra

namespace CriticalValues

private def seq : (ℕ → ℝ) →ₐ[ℝ] ℝ* :=
  { Germ.coeRingHom (hyperfilter ℕ : Filter ℕ) with commutes' := fun _ => rfl }

private theorem seq_ne {f : ℕ → ℝ} (h : ∀ᶠ n in hyperfilter ℕ, f n ≠ 0) :
    seq f ≠ 0 := by
  intro he
  have eq : ∀ᶠ n in hyperfilter ℕ, f n = 0 :=
    Germ.coe_eq.mp (show (f : Germ (hyperfilter ℕ : Filter ℕ) ℝ) = ↑(fun _ : ℕ => (0 : ℝ)) from he)
  exact (h.and eq).exists.elim fun _ e => e.1 e.2

private theorem transcendental_seq {f : ℕ → ℝ} (h : Function.Injective f) :
    Transcendental ℝ (seq f) := by
  rintro ⟨P, hp, he⟩
  rw [Polynomial.aeval_algHom_apply] at he
  apply seq_ne _ he
  have ev : ∀ᶠ n in hyperfilter ℕ, ¬P.IsRoot (f n) :=
    (h.tendsto_cofinite.mono_left hyperfilter_le_cofinite)
      (U := {x | P.IsRoot x}ᶜ) (mem_cofinite.mpr (by simpa using Polynomial.finite_setOf_isRoot hp))
  filter_upwards [ev] with n hn
  change (Pi.evalAlgHom ℝ (fun _ : ℕ => ℝ) n) (Polynomial.aeval f P) ≠ 0
  rw [← Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : ℕ => ℝ) n) f P,
    Polynomial.coe_aeval_eq_eval]
  exact hn

private theorem sum_seq {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ) :
    seq (fun n => ∑ i, f i n) = ∑ i, seq (f i) := by
  rw [← map_sum]
  congr 1
  ext n
  rw [Finset.sum_apply]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem term (D : Derivation ℝ ℝ* ℝ*) (z : κ → ℝ*) (a : κ → ℝ) (q : ℝ)
    {d : ℝ*} (hd : d ≠ 0) (sq : d ^ 2 = ∑ j, (z j - a j) ^ 2) :
    D (q / d) = -∑ j, (q / d ^ 3 * (z j - a j)) * D (z j) := by
  have zero (r : ℝ) : D r = 0 := D.map_algebraMap r
  have hs := congrArg D sq
  simp only [map_sum, Derivation.leibniz_pow, Nat.reduceSub, pow_one,
    map_sub, zero, sub_zero, smul_eq_mul, two_smul, Finset.sum_add_distrib] at hs
  have he : d * D d = ∑ j, (z j - a j) * D (z j) := by linarith
  simp only [Derivation.leibniz_div, smul_eq_mul, zero, mul_zero, zero_sub,
    mul_assoc, ← Finset.mul_sum, ← he]
  field_simp

private theorem critical (D : Derivation ℝ ℝ* ℝ*) (z : κ → ℝ*) (a : ι → κ → ℝ)
    (q : ι → ℝ) (d : ι → ℝ*) (hd : ∀ i, d i ≠ 0)
    (sq : ∀ i, d i ^ 2 = ∑ j, (z j - a i j) ^ 2)
    (bal : ∀ j, ∑ i, q i / d i ^ 3 * (z j - a i j) = 0) :
    D (∑ i, q i / d i) = 0 := by
  rw [map_sum]
  simp only [term D z _ _ (hd _) (sq _), Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, bal, zero_mul, Finset.sum_const_zero, neg_zero]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One extra coordinate records the distance to the span of the sites.
The transverse field vanishes before taking its norm. -/
private theorem coordinates (p : ι → V) (q : ι → ℝ) :
    ∃ (n : ℕ) (a : V → Option (Fin n) → ℝ),
      (∀ x i, dist x (p i) ^ 2 = ∑ j, (a x j - a (p i) j) ^ 2) ∧
      ∀ x, Equilibrium p q x → ∀ j, ∑ i, weight p q x i * (a x j - a (p i) j) = 0 := by
  let W := Submodule.span ℝ (Set.range p)
  haveI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range p)
  let b := stdOrthonormalBasis ℝ W
  let a (x : V) (j : Option (Fin (Module.finrank ℝ W))) :=
    j.elim ‖Wᗮ.orthogonalProjectionOnto x‖
      (fun k => inner ℝ (b k) (W.orthogonalProjectionOnto x))
  have perp (i : ι) : Wᗮ.orthogonalProjectionOnto (p i) = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨_, a, ?_, ?_⟩
  · intro x i
    rw [dist_eq_norm, Submodule.norm_sq_eq_add_norm_sq_projection _ W,
      ← b.sum_sq_norm_inner_right, Fintype.sum_option, add_comm]
    simp only [a, Option.elim, map_sub, perp, sub_zero, norm_zero, inner_sub_right,
      Real.norm_eq_abs, sq_abs]
  · intro x hx j
    cases j with
    | none =>
      have h := congrArg Wᗮ.orthogonalProjectionOnto hx.2
      simp only [field, map_sum, map_smul, map_sub, perp, sub_zero, ← Finset.sum_smul,
        map_zero, smul_eq_zero] at h
      simp only [a, Option.elim, perp, norm_zero, sub_zero, ← Finset.sum_mul]
      exact mul_eq_zero.mpr (h.imp_right (fun he => by rw [he, norm_zero]))
    | some j =>
      have h := congrArg (fun y => inner ℝ (b j) (W.orthogonalProjectionOnto y)) hx.2
      simpa only [a, Option.elim, field, map_sum, map_smul, map_sub, map_zero,
        inner_sum, real_inner_smul_right, inner_zero_right, inner_sub_right] using h

end CriticalValues

open CriticalValues

/-- No smoothness, support separation or affine span assumptions. -/
theorem finite_critical_values {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (p : ι → V) (q : ι → ℝ) :
    (potential p q '' {x | Equilibrium p q x}).Finite := by
  by_contra inf
  let s := Set.Infinite.natEmbedding _ inf
  choose x hx hu using fun n => (s n).property
  have inj : Function.Injective (fun n => potential p q (x n)) := by
    intro n m h
    exact s.injective (Subtype.ext ((hu n).symm.trans (h.trans (hu m))))
  obtain ⟨D, hD⟩ := exists_derivation (transcendental_seq inj)
  obtain ⟨k, a, sq, bal⟩ := coordinates p q
  let z (j : Option (Fin k)) := seq (fun n => a (x n) j)
  let d (i : ι) := seq (fun n => dist (x n) (p i))
  have hd (i : ι) : d i ≠ 0 := seq_ne (Eventually.of_forall fun n =>
    dist_ne_zero.mpr ((show Equilibrium p q (x n) from hx n).1 i))
  have hs (i : ι) : d i ^ 2 = ∑ j, (z j - a (p i) j) ^ 2 := by
    change seq (fun n => dist (x n) (p i) ^ 2) = _
    simp only [sq, sum_seq (fun j n => (a (x n) j - a (p i) j) ^ 2)]
    rfl
  have hb (j : Option (Fin k)) : ∑ i, q i / d i ^ 3 * (z j - a (p i) j) = 0 := by
    have he : (fun n => ∑ i, weight p q (x n) i * (a (x n) j - a (p i) j)) = 0 :=
      funext fun n => bal (x n) (hx n) j
    have hm := congrArg CriticalValues.seq he
    rw [sum_seq (fun i n => weight p q (x n) i * (a (x n) j - a (p i) j)), map_zero] at hm
    exact hm
  have h := critical D z (a ∘ p) q d hd hs hb
  rw [show (fun n => potential p q (x n)) = (fun n => ∑ i, q i / dist (x n) (p i)) from rfl,
    sum_seq (fun i n => q i / dist (x n) (p i))] at hD
  exact zero_ne_one (h.symm.trans hD)

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : ι → V} {q : ι → ℝ}

/-- Any infinite subset of equilibria has infinitely many points at one level. -/
theorem infinite_equilibrium_level {S : Set V} (sub : S ⊆ {x | Equilibrium p q x})
    (inf : S.Infinite) : ∃ C, {x | x ∈ S ∧ potential p q x = C}.Infinite := by
  by_contra! hf
  exact inf (Set.Finite.of_finite_fibers (potential p q)
    ((finite_critical_values p q).subset (Set.image_mono sub)) (fun C _ => hf C))

theorem infinite_exceptional_level (inf : {x | Exceptional p q x}.Infinite) :
    ∃ C, {x | Exceptional p q x ∧ potential p q x = C}.Infinite :=
  infinite_equilibrium_level (p := p) (q := q) (fun _ hx => hx.1) inf

end
end Max.Hypotheses.Electrostatics
