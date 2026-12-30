import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusRatio
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Exact rational product identities on one retained component

After more than B agreements the identity holds algebraically
modulo the component. The denominator is nonzero in its function
field because of one occupied point where it is defined. We retain
the real cleared identity as well, including at any other points
where that denominator may vanish.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusIdentity

open HeightApolloniusJet HeightApolloniusSquare HeightApolloniusRestriction
open HeightApolloniusFactors HeightApolloniusCore HeightApolloniusRatio
open MvPolynomial Set

set_option autoImplicit false
noncomputable section

variable {n r B : ℕ} {p : Fin n → Space} {s : Finset (Fin n)}
  {A P Q : Poly} {S T : Set Space}

def Identity (A : Poly) (p : Fin n → Space) (s : Finset (Fin n)) (P Q : Poly) :=
  ¬ A ∣ Q ∧ A ∣ cleared p s P Q

theorem transfer (h : Core S (cost r n) B A) (sub : T ⊆ S)
    (many : (B : ℕ∞) < (T ∩ zeroSet A).encard) (law : Law T p s P Q r) :
    Identity A p s P Q := by
  constructor
  · rintro ⟨F,rfl⟩
    have ne : (T ∩ zeroSet A).Nonempty := by
      by_contra! bad
      simp [bad] at many
    obtain ⟨x,hx,eq⟩ := ne
    exact law.live x hx (by rw [map_mul,show read x A = 0 from eq,zero_mul])
  refine h.test _ (degree law) (many.trans_le (encard_mono ?_))
  exact fun x hx => ⟨⟨sub hx.1,hx.2⟩,(relation p s P Q x).mpr (law.holds x hx.1)⟩

theorem real (id : Identity A p s P Q) (x : Space) (zero : read x A = 0) :
    (read x P)^2 = (read x Q)^2 * product p s x := by
  obtain ⟨D,e⟩ := id.2
  rw [← relation,e,map_mul,zero,zero_mul]

theorem fraction {K : Type*} [Field K] (φ : Poly →+* K) (ker : ∀ G, φ G = 0 ↔ A ∣ G)
    (id : Identity A p s P Q) :
    φ Q ≠ 0 ∧ (φ P / φ Q)^2 = ∏ j ∈ s, φ (radial (p j)) := by
  have nz := mt (ker Q).mp id.1
  have eq := (ker _).mpr id.2
  rw [cleared,map_sub,map_pow,map_mul,map_pow,map_prod,sub_eq_zero] at eq
  refine ⟨nz,?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero 2 nz),mul_comm,eq]

/-- A concrete model of the component field. -/
theorem model (ir : Irreducible A) :
    ∃ (K : Type) (_ : Field K) (φ : Poly →+* K), ∀ G, φ G = 0 ↔ A ∣ G := by
  let I := Ideal.span ({A} : Set Poly)
  haveI : I.IsPrime := (Ideal.span_singleton_prime ir.ne_zero).mpr ir.prime
  let K := FractionRing (Poly ⧸ I)
  let φ := (algebraMap (Poly ⧸ I) K).comp (Ideal.Quotient.mk I)
  refine ⟨K,inferInstance,φ,fun G => ?_⟩
  change algebraMap (Poly ⧸ I) K (Ideal.Quotient.mk I G) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusIdentity
