import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Inertia of a singular low-rank update

For a slack `A` and update `Z C Zᵀ`, two triangular changes of coordinates
eliminate the inverse border and the nonsingular part of the old slack.
A rank certificate for the remaining kernel coupling exposes one hyperbolic
pair per active channel. The resulting inertia uses only the restriction of
the Schur form to the kernel of that coupling.

The construction uses the decomposition in Appendix A of Berkolaiko, Canzani,
Cox, and Marzuola, <https://arxiv.org/abs/2004.12931>. -/

namespace Max.SingularLowRankInertia

set_option autoImplicit false

open QuadraticMap

section Border

variable {K X U N W : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup U] [Module K U]
  [AddCommGroup N] [Module K N] [AddCommGroup W] [Module K W]

/-- The quadratic form obtained by evaluating a bilinear form on its diagonal. -/
abbrev quadratic (b : X →ₗ[K] X →ₗ[K] K) : QuadraticForm K X :=
  LinearMap.BilinMap.toQuadraticMap b

/-- The mixed quadratic term `f x y` on a product. -/
def cross (f : X →ₗ[K] W →ₗ[K] K) : QuadraticForm K (X × W) :=
  quadratic (f.compl₁₂ (LinearMap.fst K X W) (LinearMap.snd K X W))

@[simp] theorem cross_apply (f : X →ₗ[K] W →ₗ[K] K) (x : X × W) :
    cross f x = f x.1 x.2 := rfl

/-- The edited energy is `A(x) + (Zᵀx)(C Zᵀx)`. The map `z` is `Zᵀ`. -/
def edited (A : QuadraticForm K X) (z : X →ₗ[K] W →ₗ[K] K)
    (C : (W →ₗ[K] K) ≃ₗ[K] W) : QuadraticForm K X :=
  A + quadratic (z.compl₁₂ LinearMap.id (C.toLinearMap.comp z))

/-- The augmented energy on the old variables and the border variables. -/
def bordered (A : QuadraticForm K X) (z : X →ₗ[K] W →ₗ[K] K)
    (C : (W →ₗ[K] K) ≃ₗ[K] W) : QuadraticForm K (X × W) :=
  A.prod (-(quadratic C.symm.toLinearMap)) + (2 : K) • cross z

/-- Eliminate the negative inverse border with the shear `y ↦ y - C Zᵀx`. -/
def eliminateBorder (A : QuadraticForm K X) (z : X →ₗ[K] W →ₗ[K] K)
    (C : (W →ₗ[K] K) ≃ₗ[K] W) (hC : ∀ v w, C.symm v w = C.symm w v) :
    (bordered A z C).IsometryEquiv ((edited A z C).prod (-(quadratic C.symm.toLinearMap))) where
  toLinearEquiv := (LinearEquiv.refl K X).skewProd (LinearEquiv.refl K W) (-(C.toLinearMap.comp z))
  map_app' := by
    rintro ⟨x, w⟩
    change A x + z x (C (z x)) + -(C.symm (w + -C (z x)) (w + -C (z x))) =
      A x + -(C.symm w w) + 2 * z x w
    simp only [map_add, map_neg, LinearEquiv.symm_apply_apply, LinearMap.add_apply,
      LinearMap.neg_apply]
    rw [hC w (C (z x)), C.symm_apply_apply]
    ring

/-- The triangular shear on the first factor. -/
def shearLeft (f : W →ₗ[K] U) : (U × W) ≃ₗ[K] U × W :=
  (LinearEquiv.prodComm K U W).trans
    (((LinearEquiv.refl K W).skewProd (LinearEquiv.refl K U) f).trans
      (LinearEquiv.prodComm K W U))

/-- Old coordinates exhibiting a nonsingular pivot and a zero quadratic block. -/
structure OldSplit (A : QuadraticForm K X) (U N : Type*) [AddCommGroup U] [Module K U]
    [AddCommGroup N] [Module K N] where
  coords : X ≃ₗ[K] U × N
  pivot : U ≃ₗ[K] (U →ₗ[K] K)
  symmetric : ∀ u v, pivot u v = pivot v u
  energy : ∀ x, A x = pivot (coords x).1 (coords x).1

namespace OldSplit

variable {A : QuadraticForm K X} (d : OldSplit A U N) (z : X →ₗ[K] W →ₗ[K] K)
  (C : (W →ₗ[K] K) ≃ₗ[K] W)

/-- The edit channels in the pivot and null coordinates, respectively. -/
def pivotChannels : U →ₗ[K] W →ₗ[K] K :=
  z.comp (d.coords.symm.toLinearMap.comp (LinearMap.inl K U N))

def nullChannels : N →ₗ[K] W →ₗ[K] K :=
  z.comp (d.coords.symm.toLinearMap.comp (LinearMap.inr K U N))

/-- Apply the certified inverse pivot to the transposed pivot channels. -/
def pivotLift : W →ₗ[K] U :=
  d.pivot.symm.toLinearMap.comp (d.pivotChannels z).flip

theorem pivotLift_pair (u : U) (w : W) :
    d.pivot (d.pivotLift z w) u = d.pivotChannels z u w := by
  change d.pivot (d.pivot.symm ((d.pivotChannels z).flip w)) u = _
  rw [d.pivot.apply_symm_apply]
  rfl

theorem channels_split (x : X) (w : W) :
    z x w = d.pivotChannels z (d.coords x).1 w + d.nullChannels z (d.coords x).2 w := by
  have hx : x = d.coords.symm ((d.coords x).1, 0) + d.coords.symm (0, (d.coords x).2) := by
    rw [← map_add]
    simp
  change z x w = z (d.coords.symm (_, 0)) w + z (d.coords.symm (0, _)) w
  conv_lhs => rw [hx, map_add, LinearMap.add_apply]
  rfl

/-- The small Schur form before restriction to the kernel of the null coupling. -/
def small : QuadraticForm K W :=
  -(quadratic C.symm.toLinearMap) - (quadratic d.pivot.toLinearMap).comp (d.pivotLift z)

/-- The unresolved bordered kernel block, with its full mixed term. -/
def core : QuadraticForm K (N × W) :=
  (0 : QuadraticForm K N).prod (d.small z C) + (2 : K) • cross (d.nullChannels z)

/-- Eliminate the nonsingular old pivot, retaining all old kernel variables. -/
def eliminatePivot : (bordered A z C).IsometryEquiv
    ((quadratic d.pivot.toLinearMap).prod (d.core z C)) where
  toLinearEquiv := (d.coords.prodCongr (LinearEquiv.refl K W)).trans
    ((LinearEquiv.prodAssoc K U N W).trans (shearLeft ((d.pivotLift z).comp (LinearMap.snd K N W))))
  map_app' := by
    rintro ⟨x, w⟩
    let u := (d.coords x).1
    let n := (d.coords x).2
    let v := d.pivotLift z w
    change d.pivot (u + v) (u + v) +
      (0 + (-(C.symm w w) - d.pivot v v) + 2 * d.nullChannels z n w) =
      A x + -(C.symm w w) + 2 * z x w
    rw [d.energy, d.channels_split z x w]
    simp only [map_add, LinearMap.add_apply, d.symmetric u v]
    change _ = d.pivot u u + _ + 2 * (d.pivotChannels z u w + d.nullChannels z n w)
    rw [show d.pivot v u = d.pivotChannels z u w from d.pivotLift_pair z u w]
    ring

/-- An explicit stable congruence for the edited form. -/
def stableCongruence (hC : ∀ v w, C.symm v w = C.symm w v) :
    ((edited A z C).prod (-(quadratic C.symm.toLinearMap))).IsometryEquiv
      ((quadratic d.pivot.toLinearMap).prod (d.core z C)) :=
  (eliminateBorder A z C hC).symm.trans (d.eliminatePivot z C)

end OldSplit

end Border

section Product

variable {K X W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup X] [Module K X] [AddCommGroup W] [Module K W]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
private theorem ncard_cases {I J : Type*} [Fintype I] [Fintype J]
    (p : I → K) (q : J → K) (test : K → Prop) :
    {k | test (Sum.elim p q k)}.ncard = {i | test (p i)}.ncard + {j | test (q j)}.ncard := by
  classical
  let a := {i | test (p i)}
  let b := {j | test (q j)}
  have hu : {k | test (Sum.elim p q k)} = Sum.inl '' a ∪ Sum.inr '' b := by
    ext k
    cases k <;> simp [a, b]
  rw [hu, Set.ncard_union_eq Set.disjoint_image_inl_image_inr,
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ Sum.inr_injective]

private def weightedProduct {I J : Type*} [Fintype I] [Fintype J] (p : I → K) (q : J → K) :
    (weightedSumSquares K (Sum.elim p q)).IsometryEquiv
      ((weightedSumSquares K p).prod (weightedSumSquares K q)) where
  toLinearEquiv := LinearEquiv.sumArrowLequivProdArrow I J K K
  map_app' := by
    intro x
    simp [weightedSumSquares_apply, Fintype.sum_sum_type]

/-- Both inertia indices and the radical dimension add under orthogonal sum. -/
theorem inertia_prod [FiniteDimensional K X] [FiniteDimensional K W]
    (P : QuadraticForm K X) (Q : QuadraticForm K W) :
    sigPos (P.prod Q) = sigPos P + sigPos Q ∧
    sigNeg (P.prod Q) = sigNeg P + sigNeg Q ∧
    Module.finrank K (P.prod Q).radical = Module.finrank K P.radical + Module.finrank K Q.radical := by
  letI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨p, ep⟩ := P.equivalent_weightedSumSquares
  obtain ⟨q, eq⟩ := Q.equivalent_weightedSumSquares
  have e := (ep.prod eq).trans (show Equivalent _ _ from ⟨(weightedProduct p q).symm⟩)
  have hp : sigPos (P.prod Q) = sigPos P + sigPos Q := by
    rw [e.sigPos_eq, ep.sigPos_eq, eq.sigPos_eq,
      QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigPos_weightedSumSquares,
      QuadraticForm.sigPos_weightedSumSquares]
    exact ncard_cases p q (0 < ·)
  have hn : sigNeg (P.prod Q) = sigNeg P + sigNeg Q := by
    rw [e.sigNeg_eq, ep.sigNeg_eq, eq.sigNeg_eq,
      QuadraticForm.sigNeg_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
      QuadraticForm.sigNeg_weightedSumSquares]
    exact ncard_cases p q (· < 0)
  refine ⟨hp, hn, ?_⟩
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := P.prod Q)
  rw [Module.finrank_prod, hp, hn] at h
  have hP := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := P)
  have hQ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  omega

end Product

section Coupling

variable {K N W H L T : Type*} [Field K]
  [AddCommGroup N] [Module K N] [AddCommGroup W] [Module K W]
  [AddCommGroup H] [Module K H] [AddCommGroup L] [Module K L] [AddCommGroup T] [Module K T]

/-- A row and column rank certificate for the kernel coupling. The paired
coordinates evaluate by the dual pairing. The two remaining spaces carry
the uncoupled old kernel and the kernel of the coupling on the border. -/
structure CouplingSplit (g : N →ₗ[K] W →ₗ[K] K) (H L T : Type*)
    [AddCommGroup H] [Module K H] [AddCommGroup L] [Module K L] [AddCommGroup T] [Module K T] where
  nullCoords : N ≃ₗ[K] (H →ₗ[K] K) × L
  borderCoords : W ≃ₗ[K] H × T
  pairing : ∀ n w, g n w = (nullCoords n).1 (borderCoords w).1

/-- The rank-many hyperbolic pairs, in dual and primal coordinates. -/
def hyperbolic (K H : Type*) [Field K] [AddCommGroup H] [Module K H] :
    QuadraticForm K ((H →ₗ[K] K) × H) :=
  (2 : K) • cross (LinearMap.id : (H →ₗ[K] K) →ₗ[K] H →ₗ[K] K)

namespace CouplingSplit

variable {g : N →ₗ[K] W →ₗ[K] K} (c : CouplingSplit g H L T)

/-- The retained coordinates parametrize exactly the border kernel. -/
theorem border_kernel_iff (w : W) :
    (∀ n, g n w = 0) ↔ (c.borderCoords w).1 = 0 := by
  constructor
  · intro hw
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro f
    simpa only [c.pairing, c.nullCoords.apply_symm_apply] using hw (c.nullCoords.symm (f, 0))
  · intro hw n
    rw [c.pairing, hw, map_zero]

/-- The form on the border kernel, expressed in its submitted basis. -/
def restricted (S : QuadraticForm K W) : QuadraticForm K T :=
  S.comp (c.borderCoords.symm.toLinearMap.comp (LinearMap.inr K H T))

/-- Coordinates on the actual kernel of the transposed coupling.
The inverse sends `t` to the border vector with active coordinates zero. -/
def kernelCoordinates : LinearMap.ker g.flip ≃ₗ[K] T where
  toFun w := (c.borderCoords w.1).2
  invFun t := ⟨c.borderCoords.symm (0, t), by
    apply LinearMap.mem_ker.mpr
    ext n
    change g n (c.borderCoords.symm (0, t)) = 0
    rw [c.pairing, c.borderCoords.apply_symm_apply, map_zero]⟩
  left_inv w := by
    apply Subtype.ext
    apply c.borderCoords.injective
    rw [c.borderCoords.apply_symm_apply]
    refine Prod.ext ?_ rfl
    symm
    apply (c.border_kernel_iff w.1).mp
    intro n
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp w.property) n
  right_inv t := by simp
  map_add' u v := by simp
  map_smul' a u := by simp

/-- Congruence with the intrinsic restriction, independently of the basis supplied. -/
def restrictionEquiv (S : QuadraticForm K W) :
    (S.restrict (LinearMap.ker g.flip)).IsometryEquiv (c.restricted S) where
  toLinearEquiv := c.kernelCoordinates
  map_app' w := congrArg S (congrArg Subtype.val (c.kernelCoordinates.symm_apply_apply w))

include c in
/-- The active dimension is the actual rank of the transposed coupling. -/
theorem rank_eq [FiniteDimensional K W] [FiniteDimensional K H] [FiniteDimensional K T] :
    Module.finrank K (LinearMap.range g.flip) = Module.finrank K H := by
  have hd := c.borderCoords.finrank_eq
  rw [Module.finrank_prod] at hd
  have hk := c.kernelCoordinates.finrank_eq
  have hr := LinearMap.finrank_range_add_finrank_ker g.flip
  omega

private def shift (B : LinearMap.BilinForm K (H × T)) : H × T →ₗ[K] H →ₗ[K] K :=
  (2 : K)⁻¹ • B.compl₁₂ ((LinearMap.inl K H T).comp (LinearMap.fst K H T)) (LinearMap.inl K H T) +
    B.compl₁₂ ((LinearMap.inr K H T).comp (LinearMap.snd K H T)) (LinearMap.inl K H T)

/-- Eliminate active kernel channels by an explicit shear. No sign or
nonsingularity assumption is imposed on the restricted remainder. -/
noncomputable def eliminate [NeZero (2 : K)] (S : QuadraticForm K W) :
    ((0 : QuadraticForm K N).prod S + (2 : K) • cross g).IsometryEquiv
      ((hyperbolic K H).prod ((0 : QuadraticForm K L).prod (c.restricted S))) := by
  letI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  let Q := S.comp c.borderCoords.symm.toLinearMap
  let B := associatedHom K Q
  let F := shift B
  refine { toLinearEquiv := (c.nullCoords.prodCongr c.borderCoords).trans
             ((shearLeft (F.prod (0 : H × T →ₗ[K] L))).trans (LinearEquiv.prodProdProdComm K _ _ _ _))
           map_app' := ?_ }
  rintro ⟨n, w⟩
  let a := (c.borderCoords w).1
  let t := (c.borderCoords w).2
  let f := (c.nullCoords n).1
  change 2 * ((f + F (a, t)) a) + (0 + S (c.borderCoords.symm (0, t))) =
    0 + S w + 2 * g n w
  have hs : S w = B (a, t) (a, t) := by
    rw [show B (a, t) (a, t) = Q (c.borderCoords w) from associated_eq_self_apply K Q _]
    exact (congrArg S (c.borderCoords.symm_apply_apply w)).symm
  have ht : S (c.borderCoords.symm (0, t)) = B (0, t) (0, t) :=
    (associated_eq_self_apply K Q (0, t)).symm
  have hb : B (a, t) (a, t) =
      B (a, 0) (a, 0) + B (0, t) (a, 0) + B (0, t) (a, 0) + B (0, t) (0, t) := by
    conv_lhs => rw [show (a, t) = (a, (0 : T)) + (0, t) by simp]
    simp only [map_add, LinearMap.add_apply, associated_isSymm K Q (a, 0) (0, t), B]
    ring
  rw [hs, ht, c.pairing, hb, LinearMap.add_apply]
  change 2 * (f a + ((2 : K)⁻¹ * B (a, 0) (a, 0) + B (0, t) (a, 0))) + _ = _ + 2 * f a
  field_simp
  ring

end CouplingSplit

end Coupling

section Inertia

variable {K X U N W H L T : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] [AddCommGroup U] [Module K U]
  [AddCommGroup N] [Module K N] [AddCommGroup W] [Module K W]
  [AddCommGroup H] [Module K H] [AddCommGroup L] [Module K L] [AddCommGroup T] [Module K T]

/-- A finite-dimensional form passes the nonnegativity test exactly at negative index zero. -/
theorem sigNeg_zero_iff_nonnegative [FiniteDimensional K X] (Q : QuadraticForm K X) : sigNeg Q = 0 ↔ ∀ x, 0 ≤ Q x := by
  classical
  letI : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨a, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have he : Equivalent Q (weightedSumSquares K a) := ⟨e⟩
  rw [he.sigNeg_eq, QuadraticForm.sigNeg_weightedSumSquares, Set.ncard_eq_zero,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x
    rw [← e.map_app, weightedSumSquares_apply]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_of_not_gt (h i)) (mul_self_nonneg _)
  · intro h i
    have hn := h (e.symm (Pi.single i 1))
    rw [← e.map_app, e.apply_symm_apply, weightedSumSquares_apply,
      Finset.sum_eq_single i] at hn
    · simpa using not_lt_of_ge hn
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp

private theorem radical_perfect (P : X ≃ₗ[K] (X →ₗ[K] K)) (symmetric : ∀ x y, P x y = P y x) :
    (quadratic P.toLinearMap).radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hxx, hall⟩ := mem_radical_iff'.mp hx
  change P x x = 0 at hxx
  apply P.injective
  rw [map_zero]
  ext y
  change P x y = 0
  have hy := hall y
  change P (x + y) (x + y) = P y y at hy
  simp only [map_add, LinearMap.add_apply, hxx, symmetric y x] at hy
  linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem radical_neg (Q : QuadraticForm K X) : (-Q).radical = Q.radical := by
  ext x
  simp [mem_radical_iff']

private theorem inertia_zero [FiniteDimensional K X] :
    sigPos (0 : QuadraticForm K X) = 0 ∧ sigNeg (0 : QuadraticForm K X) = 0 ∧
    Module.finrank K (0 : QuadraticForm K X).radical = Module.finrank K X := by
  have hz : (0 : QuadraticForm K X).radical = ⊤ := by
    ext x
    simp [mem_radical_iff']
  have hd := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (0 : QuadraticForm K X))
  rw [hz, finrank_top] at hd ⊢
  omega

/-- The coupled primal and dual directions contribute one sign of each kind per dimension. -/
theorem inertia_hyperbolic [FiniteDimensional K H] :
    sigPos (hyperbolic K H) = Module.finrank K H ∧
    sigNeg (hyperbolic K H) = Module.finrank K H ∧
    Module.finrank K (hyperbolic K H).radical = 0 := by
  have hz : (hyperbolic K H).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨f,u⟩ h
    obtain ⟨hfu, hall⟩ := mem_radical_iff'.mp h
    change 2 * f u = 0 at hfu
    have hf : f = 0 := by
      ext v
      have hv := hall (0, v)
      change 2 * ((f + 0) (u + v)) = 2 * ((0 : H →ₗ[K] K) v) at hv
      simp only [add_zero, map_add, LinearMap.zero_apply, mul_zero] at hv
      change f v = 0
      linarith
    have hu : u = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff K u).mp
      intro a
      have ha := hall (a, 0)
      change 2 * ((f + a) (u + 0)) = 2 * a 0 at ha
      simpa [hf] using ha
    exact Prod.ext hf hu
  have e : Equivalent (hyperbolic K H) (-(hyperbolic K H)) :=
    ⟨{ toLinearEquiv := (LinearEquiv.neg K).prodCongr (LinearEquiv.refl K H)
       map_app' := by
         rintro ⟨f,u⟩
         change -(2 * ((-f) u)) = 2 * f u
         simp }⟩
  have he : sigPos (hyperbolic K H) = sigNeg (hyperbolic K H) := e.sigPos_eq
  have hd := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := hyperbolic K H)
  rw [hz, finrank_bot, Module.finrank_prod, Subspace.dual_finrank_eq] at hd
  rw [hz, finrank_bot]
  omega

namespace OldSplit

variable {A : QuadraticForm K X} (d : OldSplit A U N) (z : X →ₗ[K] W →ₗ[K] K)
  (C : (W →ₗ[K] K) ≃ₗ[K] W) (c : CouplingSplit (d.nullChannels z) H L T)

/-- The complete bordered congruence, including the restricted Schur form and its radical. -/
noncomputable def reducedCongruence (hC : ∀ v w, C.symm v w = C.symm w v) :
    ((edited A z C).prod (-(quadratic C.symm.toLinearMap))).IsometryEquiv
      ((quadratic d.pivot.toLinearMap).prod
        ((hyperbolic K H).prod ((0 : QuadraticForm K L).prod (c.restricted (d.small z C))))) :=
  (d.stableCongruence z C hC).trans
    ((IsometryEquiv.refl _).prod (c.eliminate (d.small z C)))

/-- All three inertia counts follow from the small form on the border kernel.
The sign equations use addition so that natural subtraction cannot hide an
inconsistent sign count. The uncoupled null dimension is retained explicitly. -/
theorem inertia_update [FiniteDimensional K X] [FiniteDimensional K U]
    [FiniteDimensional K W] [FiniteDimensional K H] [FiniteDimensional K L] [FiniteDimensional K T]
    (hC : ∀ v w, C.symm v w = C.symm w v) :
    let R := c.restricted (d.small z C)
    let B := -(quadratic C.symm.toLinearMap)
    let P := quadratic d.pivot.toLinearMap
    sigPos (edited A z C) + sigPos B = sigPos P + Module.finrank K H + sigPos R ∧
    sigNeg (edited A z C) + sigNeg B = sigNeg P + Module.finrank K H + sigNeg R ∧
    Module.finrank K (edited A z C).radical = Module.finrank K L + Module.finrank K R.radical := by
  dsimp only
  let R := c.restricted (d.small z C)
  let B := -(quadratic C.symm.toLinearMap)
  let P := quadratic d.pivot.toLinearMap
  let Z := (0 : QuadraticForm K L).prod R
  let F := (hyperbolic K H).prod Z
  have e : Equivalent ((edited A z C).prod B) (P.prod F) := ⟨d.reducedCongruence z C c hC⟩
  obtain ⟨ep, en, ez⟩ := inertia_prod (edited A z C) B
  obtain ⟨pp, pn, pz⟩ := inertia_prod P F
  obtain ⟨fp, fn', fz⟩ := inertia_prod (hyperbolic K H) Z
  obtain ⟨zp, zn, zz⟩ := inertia_prod (0 : QuadraticForm K L) R
  obtain ⟨z0, z1, z2⟩ := inertia_zero (K := K) (X := L)
  obtain ⟨hp, hn, hh⟩ := inertia_hyperbolic (K := K) (H := H)
  have hP : Module.finrank K P.radical = 0 := by rw [radical_perfect d.pivot d.symmetric, finrank_bot]
  have hB : Module.finrank K B.radical = 0 := by
    rw [show B.radical = (quadratic C.symm.toLinearMap).radical from radical_neg _, radical_perfect C.symm hC, finrank_bot]
  have sameP := e.sigPos_eq
  have sameN := e.sigNeg_eq
  have sameZ := e.rank_radical_eq
  change sigPos (edited A z C) + sigPos B = sigPos P + Module.finrank K H + sigPos R ∧
    sigNeg (edited A z C) + sigNeg B = sigNeg P + Module.finrank K H + sigNeg R ∧
    Module.finrank K (edited A z C).radical = Module.finrank K L + Module.finrank K R.radical
  change sigPos F = _ at fp
  change sigNeg F = _ at fn'
  change Module.finrank K F.radical = _ at fz
  change sigPos Z = _ at zp
  change sigNeg Z = _ at zn
  change Module.finrank K Z.radical = _ at zz
  omega

include c in
/-- Basis-independent update in terms of the actual range of the kernel coupling
and the intrinsic restriction of the Schur form. A certificate supplies the
changes of basis used by the checker. -/
theorem inertia_update_intrinsic [FiniteDimensional K X] [FiniteDimensional K U]
    [FiniteDimensional K N] [FiniteDimensional K W] [FiniteDimensional K H]
    [FiniteDimensional K L] [FiniteDimensional K T]
    (hC : ∀ v w, C.symm v w = C.symm w v) :
    let G := (d.nullChannels z).flip
    let R := (d.small z C).restrict (LinearMap.ker G)
    let r := Module.finrank K (LinearMap.range G)
    let B := -(quadratic C.symm.toLinearMap)
    let P := quadratic d.pivot.toLinearMap
    sigPos (edited A z C) + sigPos B = sigPos P + r + sigPos R ∧
    sigNeg (edited A z C) + sigNeg B = sigNeg P + r + sigNeg R ∧
    Module.finrank K (edited A z C).radical + r = Module.finrank K N + Module.finrank K R.radical := by
  dsimp only
  have e : Equivalent ((d.small z C).restrict (LinearMap.ker (d.nullChannels z).flip))
      (c.restricted (d.small z C)) := ⟨c.restrictionEquiv _⟩
  rw [c.rank_eq, e.sigPos_eq, e.sigNeg_eq, e.rank_radical_eq]
  obtain ⟨hp, hn, hz⟩ := d.inertia_update z C c hC
  have hN := c.nullCoords.finrank_eq
  rw [Module.finrank_prod, Subspace.dual_finrank_eq] at hN
  exact ⟨hp, hn, by omega⟩

include c in
/-- For a previously admitted slack and a border with `m` negative inverse-border
directions, the new slack is nonnegative exactly at the indicated count. -/
theorem edited_nonnegative_iff [FiniteDimensional K X] [FiniteDimensional K U]
    [FiniteDimensional K N] [FiniteDimensional K W] [FiniteDimensional K H]
    [FiniteDimensional K L] [FiniteDimensional K T]
    (hA : ∀ x, 0 ≤ A x) (hC : ∀ v w, C.symm v w = C.symm w v)
    (m : ℕ) (hm : sigNeg (-(quadratic C.symm.toLinearMap)) = m) :
    (∀ x, 0 ≤ edited A z C x) ↔
      Module.finrank K (LinearMap.range (d.nullChannels z).flip) +
        sigNeg ((d.small z C).restrict (LinearMap.ker (d.nullChannels z).flip)) = m := by
  have hP : sigNeg (quadratic d.pivot.toLinearMap) = 0 := by
    apply (sigNeg_zero_iff_nonnegative _).2
    intro u
    have hu := hA (d.coords.symm (u, 0))
    rw [d.energy, d.coords.apply_symm_apply] at hu
    exact hu
  have h := (d.inertia_update_intrinsic z C c hC).2.1
  rw [hP, hm, zero_add] at h
  rw [← sigNeg_zero_iff_nonnegative]
  omega

end OldSplit

end Inertia

end Max.SingularLowRankInertia

/-- info: 'Max.SingularLowRankInertia.OldSplit.stableCongruence' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SingularLowRankInertia.OldSplit.stableCongruence

/-- info: 'Max.SingularLowRankInertia.CouplingSplit.eliminate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SingularLowRankInertia.CouplingSplit.eliminate

/-- info: 'Max.SingularLowRankInertia.OldSplit.inertia_update_intrinsic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SingularLowRankInertia.OldSplit.inertia_update_intrinsic

/-- info: 'Max.SingularLowRankInertia.OldSplit.edited_nonnegative_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.SingularLowRankInertia.OldSplit.edited_nonnegative_iff
