import Max.Remeshing.RemeshingSignedReturn
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Finite hull covers for signed endpoint gain

The squared-norm loss and the signed defect use the same start map on every
branch. A finite average gains exactly the centered variance of the physical
endpoints. Independently covered factors in an ordered product have one branch
for each tuple of vertex choices.
-/

namespace Max.WhitneyFiniteReturnCover

open LinearMap (BilinForm)
open LinearMap.BilinMap (toQuadraticMap)
open RemeshingSignedReturn (defect lossForm slack)

set_option autoImplicit false

section Algebra

variable {K Z H I : Type*} [Field K]
  [AddCommGroup Z] [Module K Z] [AddCommGroup H] [Module K H]

/-- The endpoint comparison form, using the full squared-norm loss. -/
def endpointSlack (G : BilinForm K H) (f : H →ₗ[K] K) (c : K)
    (start finish : Z →ₗ[K] H) : BilinForm K Z :=
  slack (lossForm G start finish) (defect start finish f) c

theorem endpointSlack_diag (G : BilinForm K H) (f : H →ₗ[K] K) (c : K)
    (start finish : Z →ₗ[K] H) (x : Z) :
    endpointSlack G f c start finish x x =
      c * lossForm G start finish x x - (defect start finish f x) ^ 2 := by
  rw [sq]
  rfl

/-- Output covariance is measured by the form with matrix `c G + fᵀ f`. -/
def varianceForm (G : BilinForm K H) (f : H →ₗ[K] K) (c : K) : BilinForm K H :=
  c • G + f.smulRight f

theorem varianceForm_diag (G : BilinForm K H) (f : H →ₗ[K] K) (c : K) (y : H) :
    varianceForm G f c y y = c * G y y + (f y) ^ 2 := by
  rw [sq]
  rfl

/-- Finite weighted sum of linear maps. -/
def mix [Fintype I] (w : I → K) (V : I → Z →ₗ[K] H) : Z →ₗ[K] H :=
  ∑ i, w i • V i

theorem mix_apply [Fintype I] (w : I → K) (V : I → Z →ₗ[K] H) (x : Z) :
    mix w V x = ∑ i, w i • V i x := by
  simp [mix, LinearMap.sum_apply]

private theorem centered_variance [Fintype I] (B : BilinForm K H)
    (w : I → K) (hw : ∑ i, w i = 1) (p : I → H) {m : H} (hm : ∑ i, w i • p i = m) :
    ∑ i, w i * B (p i - m) (p i - m) =
      (∑ i, w i * B (p i) (p i)) - B m m := by
  have left : ∑ i, w i * B (p i) m = B m m := by
    simpa only [LinearMap.map_sum₂, LinearMap.BilinForm.smul_left] using
      congrArg (fun z => B z m) hm
  have right : ∑ i, w i * B m (p i) = B m m := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (B m) hm
  simp only [map_sub, LinearMap.sub_apply, mul_sub, Finset.sum_sub_distrib,
    left, right, ← Finset.sum_mul, hw, one_mul]
  ring

private theorem endpointSlack_expand (G : BilinForm K H) (f : H →ₗ[K] K) (c : K)
    (start finish : Z →ₗ[K] H) (x : Z) :
    endpointSlack G f c start finish x x =
      (c * G (start x) (start x) - (f (start x)) ^ 2) +
        (2 * f (start x)) * f (finish x) - varianceForm G f c (finish x) (finish x) := by
  rw [endpointSlack_diag, varianceForm_diag, RemeshingSignedReturn.lossForm_apply,
    RemeshingSignedReturn.defect_apply]
  ring

/-- Exact slack improvement for a normalized finite mixture, even for signed
weights. The order assumptions enter only when this identity is used as a bound. -/
theorem mixture_variance [Fintype I] (G : BilinForm K H) (f : H →ₗ[K] K) (c : K)
    (start : Z →ₗ[K] H) (w : I → K) (hw : ∑ i, w i = 1)
    (V : I → Z →ₗ[K] H) (x : Z) :
    endpointSlack G f c start (mix w V) x x =
      (∑ i, w i * endpointSlack G f c start (V i) x x) +
        ∑ i, w i * varianceForm G f c (V i x - mix w V x) (V i x - mix w V x) := by
  let m := mix w V x
  have hm : ∑ i, w i • V i x = m := (mix_apply w V x).symm
  have hf : ∑ i, w i * f (V i x) = f m := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg f hm
  rw [centered_variance (varianceForm G f c) w hw (fun i => V i x) hm]
  simp_rw [endpointSlack_expand]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hw, one_mul]
  have cross (a : K) : ∑ i, w i * (a * f (V i x)) = a * f m := by
    simp_rw [mul_left_comm (w _) a, ← Finset.mul_sum, hf]
  rw [cross]
  dsimp only [m]
  ring

end Algebra

section Order

variable {K Z H I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup Z] [Module K Z] [AddCommGroup H] [Module K H]
  {G : BilinForm K H} {c : K} {f : H →ₗ[K] K} {start : Z →ₗ[K] H}

theorem varianceForm_psd (hG : G.IsPosSemidef) (hc : 0 ≤ c) (f : H →ₗ[K] K) :
    (varianceForm G f c).IsPosSemidef := by
  apply (hG.smul hc).add
  exact ⟨⟨fun x y => mul_comm (f x) (f y)⟩, ⟨fun x => mul_self_nonneg (f x)⟩⟩

theorem varianceForm_posDef (hG : (toQuadraticMap G).PosDef) (hc : 0 < c) (f : H →ₗ[K] K) :
    (toQuadraticMap (varianceForm G f c)).PosDef := by
  intro y hy
  change 0 < varianceForm G f c y y
  rw [varianceForm_diag]
  exact add_pos_of_pos_of_nonneg (mul_pos hc (hG y hy)) (sq_nonneg _)

theorem endpointSlack_psd_iff (hG : G.IsSymm) (finish : Z →ₗ[K] H) :
    (endpointSlack G f c start finish).IsPosSemidef ↔
      ∀ x, (defect start finish f x) ^ 2 ≤ c * lossForm G start finish x x := by
  apply RemeshingSignedReturn.dominance_iff
  exact ⟨fun x y => congrArg₂ (· - ·) (hG.eq (start x) (start y))
    (hG.eq (finish x) (finish y))⟩

variable [Fintype I] {w : I → K} {V : I → Z →ₗ[K] H}

/-- Every admitted state gains a nonnegative amount of slack under averaging. -/
theorem weighted_slack_le_mixture (hG : G.IsPosSemidef) (hc : 0 ≤ c)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (x : Z) :
    (∑ i, w i * endpointSlack G f c start (V i) x x) ≤
      endpointSlack G f c start (mix w V) x x := by
  rw [mixture_variance G f c start w hw₁ V x]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw₀ i) ((varianceForm_psd hG hc f).nonneg _))

theorem mixture_psd (hG : G.IsPosSemidef) (hc : 0 ≤ c) (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (branches : ∀ i, (endpointSlack G f c start (V i)).IsPosSemidef) :
    (endpointSlack G f c start (mix w V)).IsPosSemidef := by
  apply (endpointSlack_psd_iff hG.isSymm _).2
  intro x
  apply sub_nonneg.mp
  rw [← endpointSlack_diag]
  exact (Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) ((branches i).nonneg x)).trans
    (weighted_slack_le_mixture hG hc hw₀ hw₁ x)

theorem convexHull_psd {S : Set (Z →ₗ[K] H)} {finish : Z →ₗ[K] H}
    (hG : G.IsPosSemidef) (hc : 0 ≤ c) (covered : finish ∈ convexHull K S)
    (vertices : ∀ v ∈ S, (endpointSlack G f c start v).IsPosSemidef) :
    (endpointSlack G f c start finish).IsPosSemidef := by
  obtain ⟨I, inst, w, v, hw₀, hw₁, hv, rfl⟩ := mem_convexHull_iff_exists_fintype.mp covered
  exact mixture_psd hG hc hw₀ hw₁ fun i => vertices _ (hv i)

/-- Any strictly certified branch of positive weight makes the mixture strict
on that state, including when the mass is singular. -/
theorem mixture_strict_of_branch (hG : G.IsPosSemidef) (hc : 0 ≤ c) (hw₀ : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (x : Z) (branches : ∀ i, 0 ≤ endpointSlack G f c start (V i) x x)
    {j : I} (weight : 0 < w j) (strict : 0 < endpointSlack G f c start (V j) x x) :
    0 < endpointSlack G f c start (mix w V) x x := by
  apply lt_of_lt_of_le _ (weighted_slack_le_mixture hG hc hw₀ hw₁ x)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw₀ i) (branches i))
    ⟨j, Finset.mem_univ _, mul_pos weight strict⟩

/-- Tightness requires every supported branch to be tight and to give exactly
the same physical endpoint on the state. Zero weights impose no conditions. -/
theorem mixture_eq_zero_iff (hG : (toQuadraticMap G).PosDef) (hc : 0 < c)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (x : Z)
    (branches : ∀ i, 0 ≤ endpointSlack G f c start (V i) x x) :
    endpointSlack G f c start (mix w V) x x = 0 ↔
      ∀ i, 0 < w i → endpointSlack G f c start (V i) x x = 0 ∧ V i x = mix w V x := by
  let d := fun i => V i x - mix w V x
  have pv := varianceForm_posDef hG hc f
  have hs (i : I) := mul_nonneg (hw₀ i) (branches i)
  have hv (i : I) : 0 ≤ w i * varianceForm G f c (d i) (d i) :=
    mul_nonneg (hw₀ i) (pv.nonneg _)
  rw [mixture_variance G f c start w hw₁ V x, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => add_nonneg (hs i) (hv i))]
  constructor
  · intro h i hi
    obtain ⟨s, v⟩ := (add_eq_zero_iff_of_nonneg (hs i) (hv i)).mp (h i (Finset.mem_univ _))
    exact ⟨(mul_eq_zero.mp s).resolve_left hi.ne',
      sub_eq_zero.mp (pv.anisotropic (d i) ((mul_eq_zero.mp v).resolve_left hi.ne'))⟩
  · intro h i _
    rcases (hw₀ i).lt_or_eq with hi | hi
    · obtain ⟨s, e⟩ := h i hi
      simp [s, d, e]
    · simp [← hi]

/-- Two supported branches with distinct outputs give strict slack on the
tested state, even if both vertex comparisons are tight. -/
theorem mixture_strict_of_distinct (hG : (toQuadraticMap G).PosDef) (hc : 0 < c)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (x : Z)
    (branches : ∀ i, 0 ≤ endpointSlack G f c start (V i) x x)
    {i j : I} (hi : 0 < w i) (hj : 0 < w j) (distinct : V i x ≠ V j x) :
    0 < endpointSlack G f c start (mix w V) x x := by
  apply lt_of_le_of_ne
  · rw [mixture_variance G f c start w hw₁ V x]
    exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hw₀ k) (branches k))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hw₀ k) ((varianceForm_posDef hG hc f).nonneg _))
  · intro h
    have eqs := (mixture_eq_zero_iff hG hc hw₀ hw₁ x branches).mp h.symm
    exact distinct ((eqs i hi).2.trans (eqs j hj).2.symm)

end Order

section Product

variable {K R : Type*} [Field K] [Fintype R] {J : R → Type*}

/-- A tuple of independent vertex choices receives the product of its weights. -/
def productWeight (w : (r : R) → J r → K) (j : (r : R) → J r) : K :=
  ∏ r, w r (j r)

theorem productWeight_sum [DecidableEq R] [∀ r, Fintype (J r)]
    (w : (r : R) → J r → K) (hw : ∀ r, ∑ j, w r j = 1) :
    ∑ j, productWeight w j = 1 := by
  unfold productWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun r _ => hw r

/-- Multilinear assembly distributes over independently mixed factors. Each
factor may have its own space, finite vertex type, and weights. -/
theorem multilinear_expansion [DecidableEq R] [∀ r, Fintype (J r)] {E : R → Type*}
    [∀ r, AddCommGroup (E r)] [∀ r, Module K (E r)] {F : Type*} [AddCommGroup F] [Module K F]
    (P : MultilinearMap K E F) (w : (r : R) → J r → K) (v : (r : R) → J r → E r) :
    P (fun r => ∑ j, w r j • v r j) =
      ∑ j, productWeight w j • P (fun r => v r (j r)) := by
  rw [P.map_sum (fun r j => w r j • v r j)]
  exact Finset.sum_congr rfl fun j _ => P.map_smul_univ (fun r => w r (j r)) _

variable [LinearOrder K] [IsStrictOrderedRing K] {w : (r : R) → J r → K}

theorem productWeight_nonneg (hw : ∀ r j, 0 ≤ w r j) (j : (r : R) → J r) :
    0 ≤ productWeight w j :=
  Finset.prod_nonneg fun r _ => hw r (j r)

theorem productWeight_pos {j : (r : R) → J r} (hw : ∀ r, 0 < w r (j r)) :
    0 < productWeight w j :=
  Finset.prod_pos fun r _ => hw r

/-- Pointwise membership in each pivot hull covers the assembled endpoint by
the products of actual pivot choices. This also accommodates fixed bridges in
a multilinear assembly. -/
theorem multilinear_mem_vertexHull [DecidableEq R] {E : R → Type*}
    [∀ r, AddCommGroup (E r)] [∀ r, Module K (E r)] {F : Type*} [AddCommGroup F] [Module K F]
    (P : MultilinearMap K E F) {S : (r : R) → Set (E r)} {a : (r : R) → E r}
    (covered : ∀ r, a r ∈ convexHull K (S r)) :
    P a ∈ convexHull K (P '' Set.univ.pi S) := by
  classical
  choose J inst w v hw₀ hw₁ hv hmix using fun r =>
    mem_convexHull_iff_exists_fintype.mp (covered r)
  letI := inst
  apply mem_convexHull_of_exists_fintype (productWeight w) (fun j => P (fun r => v r (j r)))
    (productWeight_nonneg hw₀) (productWeight_sum w hw₁)
  · exact fun j => ⟨_, fun r _ => hv r (j r), rfl⟩
  · simpa only [hmix] using (multilinear_expansion P w v).symm

/-- A finite family of independent factor hulls suffices to transfer all
vertex comparisons through a typed multilinear endpoint assembly. -/
theorem multilinear_psd [DecidableEq R] {E : R → Type*}
    [∀ r, AddCommGroup (E r)] [∀ r, Module K (E r)] {Z H : Type*}
    [AddCommGroup Z] [Module K Z] [AddCommGroup H] [Module K H]
    (P : MultilinearMap K E (Z →ₗ[K] H)) {S : (r : R) → Set (E r)} {a : (r : R) → E r}
    {G : BilinForm K H} {f : H →ₗ[K] K} {c : K} {start : Z →ₗ[K] H}
    (hG : G.IsPosSemidef) (hc : 0 ≤ c) (covered : ∀ r, a r ∈ convexHull K (S r))
    (vertices : ∀ v : (r : R) → E r, (∀ r, v r ∈ S r) →
      (endpointSlack G f c start (P v)).IsPosSemidef) :
    (endpointSlack G f c start (P a)).IsPosSemidef := by
  apply convexHull_psd hG hc (multilinear_mem_vertexHull P covered)
  rintro _ ⟨v, hv, rfl⟩
  exact vertices v fun r => hv r (Set.mem_univ _)

/-- One positive-weight tuple with strict slack suffices for any typed
multilinear assembly, even if its weight is arbitrarily small. -/
theorem multilinear_strict_of_branch [DecidableEq R] [∀ r, Fintype (J r)] {E : R → Type*}
    [∀ r, AddCommGroup (E r)] [∀ r, Module K (E r)] {Z H : Type*}
    [AddCommGroup Z] [Module K Z] [AddCommGroup H] [Module K H]
    (P : MultilinearMap K E (Z →ₗ[K] H)) (V : (r : R) → J r → E r)
    {G : BilinForm K H} {f : H →ₗ[K] K} {c : K} {start : Z →ₗ[K] H}
    (hG : G.IsPosSemidef) (hc : 0 ≤ c) (hw₀ : ∀ r j, 0 ≤ w r j) (hw₁ : ∀ r, ∑ j, w r j = 1)
    (x : Z) (vertices : ∀ j : (r : R) → J r, 0 ≤ endpointSlack G f c start
      (P (fun r => V r (j r))) x x)
    (p : (r : R) → J r) (supported : ∀ r, 0 < w r (p r))
    (strict : 0 < endpointSlack G f c start (P (fun r => V r (p r))) x x) :
    0 < endpointSlack G f c start (P (fun r => ∑ j, w r j • V r j)) x x := by
  rw [multilinear_expansion P w V]
  exact mixture_strict_of_branch hG hc (productWeight_nonneg hw₀) (productWeight_sum w hw₁)
    x vertices (productWeight_pos supported) strict

end Product

section TypedBridges

variable {K : Type*} [Field K] {n : ℕ}

/-- Compose consecutive maps between different coordinate spaces, in traversal
order. The multilinearity proof also covers the empty return. -/
def chainAssembly (n : ℕ) (E : Fin (n+1) → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] :
    MultilinearMap K (fun i : Fin n => E i.castSucc →ₗ[K] E i.succ)
      (E 0 →ₗ[K] E (Fin.last n)) := by
  induction n with
  | zero => exact MultilinearMap.constOfIsEmpty K _ LinearMap.id
  | succ n ih =>
    let prefixSpaces : Fin (n+1) → Type _ := fun i => E i.castSucc
    exact ((LinearMap.llcomp K (E 0) (E (Fin.last n).castSucc)
      (E (Fin.last (n+1)))).flip.compMultilinearMap (ih prefixSpaces)).uncurryRight

theorem chainAssembly_zero (E : Fin 1 → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (a : (i : Fin 0) → E i.castSucc →ₗ[K] E i.succ) :
    chainAssembly 0 E a = LinearMap.id := rfl

theorem chainAssembly_succ (E : Fin (n+2) → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (a : (i : Fin (n+1)) → E i.castSucc →ₗ[K] E i.succ) :
    chainAssembly (n+1) E a = (a (Fin.last n)).comp
      (chainAssembly n (fun i => E i.castSucc) (fun i => a i.castSucc)) := rfl

variable {Z H : Type*} [AddCommGroup Z] [Module K Z] [AddCommGroup H] [Module K H]

/-- Each variable run acts in its own coordinate space and is followed by the
fixed bridge to the next space. Inlet and outlet maps bind the physical
endpoints. Use this assembly with `multilinear_psd` or `multilinear_strict_of_branch`. -/
def bridgedReturn (E : Fin (n+1) → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (bridge : (i : Fin n) → E i.castSucc →ₗ[K] E i.succ)
    (inlet : Z →ₗ[K] E 0) (outlet : E (Fin.last n) →ₗ[K] H) :
    MultilinearMap K (fun i : Fin n => Module.End K (E i.castSucc)) (Z →ₗ[K] H) :=
  let stages := (chainAssembly n E).compLinearMap
    (fun i => LinearMap.llcomp K _ _ _ (bridge i))
  let endpoint := (LinearMap.llcomp K Z _ H outlet).comp (LinearMap.lcomp K _ inlet)
  endpoint.compMultilinearMap stages

theorem bridgedReturn_apply (E : Fin (n+1) → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (bridge : (i : Fin n) → E i.castSucc →ₗ[K] E i.succ)
    (inlet : Z →ₗ[K] E 0) (outlet : E (Fin.last n) →ₗ[K] H)
    (a : (i : Fin n) → Module.End K (E i.castSucc)) :
    bridgedReturn E bridge inlet outlet a =
      outlet.comp ((chainAssembly n E (fun i => (bridge i).comp (a i))).comp inlet) := rfl

end TypedBridges

section OrderedReturn

variable {K Z H : Type*} [Field K] [AddCommGroup Z] [Module K Z] [AddCommGroup H] [Module K H]
  {n : ℕ} {J : Fin n → Type*}

/-- Composition in written matrix order. The rightmost factor acts first, and
the empty product is the identity. -/
def runProduct (a : Fin n → Module.End K H) : Module.End K H :=
  (List.ofFn a).prod

/-- Exact physical endpoints of a product cover, with one independent pivot
per factor and a common admitted start map. -/
theorem runProduct_mix [∀ r, Fintype (J r)] (start : Z →ₗ[K] H) (w : (r : Fin n) → J r → K)
    (V : (r : Fin n) → J r → Module.End K H) :
    (runProduct (fun r => mix (w r) (V r))).comp start =
      mix (productWeight w) (fun j => (runProduct (fun r => V r (j r))).comp start) := by
  have h := multilinear_expansion (MultilinearMap.mkPiAlgebraFin K n (Module.End K H)) w V
  change runProduct (fun r => mix (w r) (V r)) =
    mix (productWeight w) (fun j => runProduct (fun r => V r (j r))) at h
  rw [h]
  ext x
  simp [mix_apply]

variable [LinearOrder K] [IsStrictOrderedRing K]
  {G : BilinForm K H} {c : K} {f : H →ₗ[K] K} {start : Z →ₗ[K] H}

theorem runProduct_mem_vertexHull {S : Fin n → Set (Module.End K H)}
    {a : Fin n → Module.End K H} (covered : ∀ r, a r ∈ convexHull K (S r)) :
    runProduct a ∈ convexHull K (runProduct '' Set.univ.pi S) :=
  multilinear_mem_vertexHull (MultilinearMap.mkPiAlgebraFin K n (Module.End K H)) covered

/-- Vertex gain certificates for all choice tuples transfer to the physical
return with those independently covered factors. -/
theorem runProduct_psd {S : Fin n → Set (Module.End K H)} {a : Fin n → Module.End K H}
    (hG : G.IsPosSemidef) (hc : 0 ≤ c) (covered : ∀ r, a r ∈ convexHull K (S r))
    (vertices : ∀ v : Fin n → Module.End K H, (∀ r, v r ∈ S r) →
      (endpointSlack G f c start ((runProduct v).comp start)).IsPosSemidef) :
    (endpointSlack G f c start ((runProduct a).comp start)).IsPosSemidef :=
  multilinear_psd ((LinearMap.lcomp K H start).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin K n (Module.End K H))) hG hc covered vertices

/-- A finite return is strict on `x` if one independently supported tuple is
strict there and every other tuple satisfies the non-strict comparison. -/
theorem runProduct_strict_of_branch [∀ r, Fintype (J r)]
    {w : (r : Fin n) → J r → K} {V : (r : Fin n) → J r → Module.End K H}
    (hG : G.IsPosSemidef) (hc : 0 ≤ c) (hw₀ : ∀ r j, 0 ≤ w r j) (hw₁ : ∀ r, ∑ j, w r j = 1)
    (x : Z) (vertices : ∀ j : (r : Fin n) → J r, 0 ≤ endpointSlack G f c start
      ((runProduct (fun r => V r (j r))).comp start) x x)
    (p : (r : Fin n) → J r) (supported : ∀ r, 0 < w r (p r))
    (strict : 0 < endpointSlack G f c start ((runProduct (fun r => V r (p r))).comp start) x x) :
    0 < endpointSlack G f c start ((runProduct (fun r => mix (w r) (V r))).comp start) x x :=
  multilinear_strict_of_branch ((LinearMap.lcomp K H start).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin K n (Module.End K H))) V hG hc hw₀ hw₁ x vertices p supported strict

end OrderedReturn

end Max.WhitneyFiniteReturnCover

/-- info: 'Max.WhitneyFiniteReturnCover.mixture_variance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFiniteReturnCover.mixture_variance

/-- info: 'Max.WhitneyFiniteReturnCover.mixture_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFiniteReturnCover.mixture_eq_zero_iff

/-- info: 'Max.WhitneyFiniteReturnCover.multilinear_psd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyFiniteReturnCover.multilinear_psd
