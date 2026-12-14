import Max.Arithmetic.DyadicJetMarked
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Duality for one column over a monogenic order

Pair two inputs by the top coefficient of their product modulo the
defining polynomial. Reduction modulo a dyadic denominator leaves
a perfect pairing on the finite image of any one multiplier.
-/

namespace Max.Arithmetic.DyadicJetFrontier

open Polynomial DyadicJetIntegral

set_option autoImplicit false

noncomputable section

private abbrev Residue (s : ℕ) := R ⧸ Ideal.span {(2 : R)^s}

private def top (s : ℕ) (F : R[X]) : R[X] →ₗ[R] Residue s :=
  (Ideal.Quotient.mkₐ R _).toLinearMap.comp
    ((lcoeff R (F.natDegree - 1)).comp (modByMonicHom F))

/-- A nonzero remainder can be shifted to expose its leading coefficient
after reduction. Its leading coefficient over R may disappear. -/
private theorem detect (s : ℕ) {F : R[X]} (hm : F.Monic) (hd : F ≠ 1) (p : R[X]) :
    C ((2 : R)^s) ∣ p %ₘ F ↔ ∀ t, top s F (p*t) = 0 := by
  let ρ := Ideal.Quotient.mk (Ideal.span {(2 : R)^s})
  have clear (x : R[X]) : C ((2 : R)^s) ∣ x ↔ x.map ρ = 0 := by
    rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
    simp only [coeff_map, coeff_zero, ρ, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have test (x : R[X]) :
      top s F x = (x.map ρ %ₘ F.map ρ).coeff (F.natDegree-1) := by
    rw [← map_modByMonic ρ hm, coeff_map]
    rfl
  rw [clear, map_modByMonic ρ hm, modByMonic_eq_zero_iff_dvd (hm.map ρ)]
  constructor
  · intro h t
    rw [test, Polynomial.map_mul, (modByMonic_eq_zero_iff_dvd (hm.map ρ)).mpr
      (dvd_mul_of_dvd_left h _), coeff_zero]
  intro h
  rw [← modByMonic_eq_zero_iff_dvd (hm.map ρ)]
  by_contra hn
  letI : Nontrivial (Residue s) := by
    by_contra bad
    haveI := not_nontrivial_iff_subsingleton.mp bad
    exact hn (Polynomial.ext fun _ => Subsingleton.elim _ _)
  let r := p.map ρ %ₘ F.map ρ
  change r ≠ 0 at hn
  have lt : r.natDegree < F.natDegree := by
    unfold r
    rw [← map_modByMonic ρ hm]
    exact natDegree_map_le.trans_lt (natDegree_modByMonic_lt _ hm hd)
  let j := F.natDegree - 1 - r.natDegree
  have eq : F.natDegree - 1 = r.natDegree + j := by unfold j; omega
  have small : (r * X^j) %ₘ F.map ρ = r * X^j := by
    rw [modByMonic_eq_self_iff (hm.map ρ)]
    apply degree_lt_degree
    rw [natDegree_mul_X_pow _ hn, hm.natDegree_map]
    omega
  have red : (p.map ρ * X^j) %ₘ F.map ρ = r * X^j := by
    refine Eq.trans (modByMonic_eq_of_dvd_sub (hm.map ρ) ?_) small
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_neg.mp (by rw [neg_sub]; exact dvd_modByMonic_sub _ _)) _
  specialize h (X^j)
  rw [test, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, red, eq,
    coeff_mul_X_pow] at h
  exact (leadingCoeff_ne_zero.mpr hn) h

/-- Top coefficient after multiplication and monic division. -/
def coefficient (F a : R[X]) : R[X] →ₗ[R] R :=
  ((lcoeff R (F.natDegree - 1)).comp (modByMonicHom F)).comp (LinearMap.mul R _ a)

/-- One linear reading detects membership after allowing all polynomial shifts. -/
theorem reading (s : ℕ) {F : R[X]} (hm : F.Monic) (hd : F ≠ 1) (a f : R[X]) :
    C ((2 : R)^s) ∣ (a*f) %ₘ F ↔ ∀ t, (2 : R)^s ∣ coefficient F a (f*t) := by
  rw [detect _ hm hd]
  refine forall_congr' fun t => ?_
  rw [mul_assoc]
  change Ideal.Quotient.mk (Ideal.span {(2 : R)^s}) (coefficient F a (f*t)) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- The marked quotient has enough test vectors to represent every
residue-valued functional on it. -/
private theorem represent {s : ℕ} (L : R[X] →ₗ[R] Residue s)
    (K : Submodule R R[X]) [Finite (R[X] ⧸ K)] (a : R[X]) (B : R[X] →ₗ[R] Residue s)
    (ha : ∀ f, f ∈ K ↔ ∀ t, L (a*f*t) = 0)
    (hb : ∀ f ∈ K, B f = 0) :
    ∃ g, ∀ t, L (a*g*t) = B t := by
  let χ := (ZMod.stdAddChar (N := 2^s)).compAddMonoidHom
    (DyadicJetCard.residues s).symm.toRingHom.toAddMonoidHom
  have one : Function.Injective χ :=
    ZMod.injective_stdAddChar.comp (DyadicJetCard.residues s).symm.injective
  let dual (T : R[X] →ₗ[R] Residue s) (hx : ∀ f ∈ K, T f = 0) : AddChar (R[X] ⧸ K) ℂ :=
    χ.compAddMonoidHom (K.liftQ T (fun f hf => hx f hf)).toAddMonoidHom
  have killed (g : R[X]) (f : R[X]) (hf : f ∈ K) : L (a*g*f) = 0 := by
    rw [mul_right_comm]
    exact (ha f).mp hf g
  let Φ (x : R[X] ⧸ K) := dual (L.comp (LinearMap.mul R _ (a*x.out))) (killed x.out)
  have inj : Function.Injective Φ := by
    intro x y he
    have eq : Submodule.Quotient.mk x.out = (Submodule.Quotient.mk y.out : R[X] ⧸ K) := by
      rw [Submodule.Quotient.eq, ha]
      intro t
      rw [mul_sub, sub_mul, map_sub, sub_eq_zero]
      exact one (congrArg (fun ψ : AddChar (R[X] ⧸ K) ℂ => ψ (Submodule.Quotient.mk t)) he)
    simpa only [Submodule.Quotient.mk_out] using eq
  letI := Fintype.ofFinite (R[X] ⧸ K)
  have le : Nat.card (AddChar (R[X] ⧸ K) ℂ) ≤ Nat.card (R[X] ⧸ K) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact AddChar.card_addChar_le _ _
  obtain ⟨x, hx⟩ := (inj.bijective_of_nat_card_le le).2 (dual B hb)
  refine ⟨x.out, fun t => ?_⟩
  exact one (congrArg (fun ψ : AddChar (R[X] ⧸ K) ℂ => ψ (Submodule.Quotient.mk t)) hx)

/-- Membership in the span of one multiplier modulo the integral order
is equivalent to vanishing on all inputs killed by that multiplier. -/
theorem duality (s : ℕ) {F : R[X]} (hm : F.Monic) (hd : F ≠ 1)
    (K : Submodule R R[X]) [Finite (R[X] ⧸ K)] (a b : R[X])
    (ha : ∀ f, f ∈ K ↔ C ((2 : R)^s) ∣ (a*f) %ₘ F) :
    (∃ g, C ((2 : R)^s) ∣ (b-a*g) %ₘ F) ↔
      ∀ f ∈ K, C ((2 : R)^s) ∣ (b*f) %ₘ F := by
  simp_rw [detect s hm hd] at ha ⊢
  constructor
  · rintro ⟨g, hg⟩ f hf t
    have eq := hg (f*t)
    rw [sub_mul, ← mul_assoc, ← mul_assoc, mul_right_comm a g f, map_sub,
      mul_assoc (a*f), (ha f).mp hf (g*t), sub_zero] at eq
    exact eq
  intro h
  obtain ⟨g,hg⟩ := represent (top s F) K a ((top s F).comp (LinearMap.mul R _ b)) ha
    (fun f hf => by simpa only [mul_one, LinearMap.comp_apply, LinearMap.mul_apply'] using h f hf 1)
  refine ⟨g,fun t => ?_⟩
  rw [sub_mul, map_sub, sub_eq_zero]
  exact (hg t).symm

/-- Represent an integral linear functional that vanishes modulo the
denominator on K by pairing against one polynomial. -/
theorem represent_reading {s : ℕ} {K : Submodule R R[X]} [Finite (R[X] ⧸ K)]
    {L : R[X] →ₗ[R] R} (B : R[X] →ₗ[R] R)
    (hL : ∀ f, f ∈ K ↔ ∀ t, (2 : R)^s ∣ L (f*t))
    (hB : ∀ f ∈ K, (2 : R)^s ∣ B f) :
    ∃ r, ∀ t, (2 : R)^s ∣ L (r*t) - B t := by
  let π := (Ideal.Quotient.mkₐ R (Ideal.span {(2 : R)^s})).toLinearMap
  have vanish (x : R) : π x = 0 ↔ (2 : R)^s ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  obtain ⟨r,hr⟩ := represent (π.comp L) K 1 (π.comp B)
    (fun f => by simp only [one_mul, LinearMap.comp_apply, vanish, hL])
    (fun f hf => (vanish _).mpr (hB f hf))
  refine ⟨r,fun t => ?_⟩
  rw [← vanish, map_sub, sub_eq_zero]
  simpa only [one_mul, LinearMap.comp_apply] using hr t

end
end Max.Arithmetic.DyadicJetFrontier
