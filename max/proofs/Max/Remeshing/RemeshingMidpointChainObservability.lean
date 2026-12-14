import Max.Remeshing.RemeshingMidpointObservability

/-! # Endpoint observability on the reflected PEC chain

The free sector edges join consecutive magnetic faces. Its incidence, diagonal
electric inverse mass and diagonal magnetic mass determine the first-order
Maxwell equations. Endpoint moments propagate through alternating face and
edge coordinates. The homogeneous total-flux equation determines the last face.
-/

namespace Max.RemeshingMidpointChainObservability

set_option autoImplicit false

open RemeshingMidpointObservability (prefixObservation prefixObservation_ker_finrank_eq
  temporalObservation mem_temporalObservation_ker midpoint_observation_kernel_eq midpoint_invariant_iff)

variable {K : Type*} [Field K] {n : ℕ}

abbrev Edges (K : Type*) (n : ℕ) := Fin n → K
abbrev Faces (K : Type*) (n : ℕ) := Fin (n + 1) → K

/-- Oriented magnetic face fluxes add without area weights. -/
def totalFlux (K : Type*) [Field K] (n : ℕ) : Faces K n →ₗ[K] K :=
  ∑ j : Fin (n + 1), LinearMap.proj j

@[simp] theorem totalFlux_apply (b : Faces K n) : totalFlux K n b = ∑ j, b j := by
  simp [totalFlux, LinearMap.sum_apply]

abbrev ZeroFlux (K : Type*) [Field K] (n : ℕ) := (totalFlux K n).ker
abbrev Sector (K : Type*) [Field K] (n : ℕ) := Edges K n × ZeroFlux K n

private def incoming (j : Fin (n + 1)) : Edges K n →ₗ[K] K :=
  Fin.cases 0 (fun i => LinearMap.proj i) j

private def outgoing (j : Fin (n + 1)) : Edges K n →ₗ[K] K :=
  Fin.lastCases 0 (fun i => LinearMap.proj i) j

/-- The signed path incidence. The two missing end edges have PEC coefficient zero. -/
def pathCurl (K : Type*) [Field K] (n : ℕ) : Edges K n →ₗ[K] Faces K n :=
  LinearMap.pi fun j => outgoing j - incoming j

def pathCurlTranspose (K : Type*) [Field K] (n : ℕ) : Faces K n →ₗ[K] Edges K n :=
  LinearMap.pi fun i => (LinearMap.proj i.castSucc : Faces K n →ₗ[K] K) - LinearMap.proj i.succ

/-- Summation by parts identifies the transpose of the actual signed incidence. -/
theorem pathCurl_pairing (e : Edges K n) (b : Faces K n) :
    ∑ j, b j * pathCurl K n e j = ∑ i, pathCurlTranspose K n b i * e i := by
  simp only [pathCurl, pathCurlTranspose, LinearMap.pi_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun j => b j * outgoing j e),
    Fin.sum_univ_succ (fun j => b j * incoming j e)]
  simp [outgoing, incoming]

def diagonal {ι : Type*} (weight : ι → K) : Module.End K (ι → K) :=
  LinearMap.pi fun i => weight i • LinearMap.proj i

theorem pathCurl_total (e : Edges K n) : totalFlux K n (pathCurl K n e) = 0 := by
  simp only [totalFlux_apply, pathCurl, LinearMap.pi_apply, LinearMap.sub_apply,
    Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (fun j => outgoing j e), Fin.sum_univ_succ (fun j => incoming j e)]
  simp [outgoing, incoming]

/-- The sector force is the inverse free-edge mass times the difference of the
two incident mass-weighted magnetic fluxes. -/
def pathForce (κ : Edges K n) (m : Faces K n) : Faces K n →ₗ[K] Edges K n :=
  LinearMap.pi fun i =>
    κ i • (m i.castSucc • LinearMap.proj i.castSucc - m i.succ • LinearMap.proj i.succ)

@[simp] theorem pathForce_apply (κ : Edges K n) (m b : Faces K n) (i : Fin n) :
    pathForce κ m b i = κ i * (m i.castSucc * b i.castSucc - m i.succ * b i.succ) := rfl

theorem pathForce_mass_equation (κ : Edges K n) (m : Faces K n) (hκ : ∀ i, κ i ≠ 0) :
    (diagonal (fun i => (κ i)⁻¹)).comp (pathForce κ m) =
      (pathCurlTranspose K n).comp (diagonal m) := by
  apply LinearMap.ext
  intro b
  funext i
  change (κ i)⁻¹ * (κ i * _) = _
  rw [inv_mul_cancel_left₀ (hκ i)]
  rfl

def sectorCurl (K : Type*) [Field K] (n : ℕ) : Edges K n →ₗ[K] ZeroFlux K n :=
  (pathCurl K n).codRestrict _ fun e => pathCurl_total e

variable {E B : Type*} [AddCommGroup E] [Module K E] [AddCommGroup B] [Module K B]

/-- The force and Faraday signs of the source-free first-order generator. -/
def maxwell (H : B →ₗ[K] E) (C : E →ₗ[K] B) : Module.End K (E × B) :=
  (H.comp (LinearMap.snd K E B)).prod (-(C.comp (LinearMap.fst K E B)))

def sectorGenerator (κ : Edges K n) (m : Faces K n) : Module.End K (Sector K n) :=
  maxwell ((pathForce κ m).comp (totalFlux K n).ker.subtype) (sectorCurl K n)

/-- The signed face flux in the unchanged exterior triangle. -/
def endpoint (K : Type*) [Field K] (n : ℕ) : Sector K n →ₗ[K] K :=
  ((LinearMap.proj 0).comp (totalFlux K n).ker.subtype).comp
    (LinearMap.snd K (Edges K n) (ZeroFlux K n))

theorem sector_finrank (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (Sector K n) = 2 * n := by
  have onto : Function.Surjective (totalFlux K n) := fun t =>
    ⟨Pi.single 0 t, by simp [totalFlux_apply, Pi.single_apply]⟩
  have dims := (totalFlux K n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin] at dims
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  change n + Module.finrank K (totalFlux K n).ker = 2 * n
  omega

/-- The first `2n` endpoint generator moments separate the homogeneous
electric/magnetic sector. From zero readings at coordinate `j`, Faraday's law
recovers edge `j`, then the force equation recovers face `j+1`. -/
theorem endpoint_moments_separate (κ : Edges K n) (m : Faces K n)
    (hκ : ∀ i, κ i ≠ 0) (hm : ∀ j, m j ≠ 0) (x : Sector K n)
    (hidden : ∀ t < 2 * n, endpoint K n ((sectorGenerator κ m ^ t) x) = 0) : x = 0 := by
  let state (t : ℕ) := (sectorGenerator κ m ^ t) x
  have next (t : ℕ) : state (t + 1) = sectorGenerator κ m (state t) := by
    simp only [state, pow_succ', Module.End.mul_apply]
  have faraday (i : Fin n) (t : ℕ) :
      ((state (t + 1)).2 : Faces K n) i.castSucc =
        incoming i.castSucc (state t).1 - (state t).1 i := by
    rw [next]
    change -(outgoing i.castSucc (state t).1 - incoming i.castSucc (state t).1) = _
    simp only [outgoing, Fin.lastCases_castSucc, LinearMap.proj_apply,
      neg_sub]
  have force (i : Fin n) (t : ℕ) :
      (state (t + 1)).1 i = κ i * (m i.castSucc * ((state t).2 : Faces K n) i.castSucc -
        m i.succ * ((state t).2 : Faces K n) i.succ) := by rw [next]; rfl
  have frontier (j : Fin (n + 1)) :
      (∀ t, t + 2 * j.val < 2 * n → ((state t).2 : Faces K n) j = 0) ∧
      (∀ t, t + 2 * j.val ≤ 2 * n → incoming j (state t).1 = 0) := by
    induction j using Fin.induction with
    | zero =>
      exact ⟨fun t ht => hidden t (by simpa using ht), fun _ _ => rfl⟩
    | succ i ih =>
      have edge (t : ℕ) (ht : t + 2 * i.succ.val ≤ 2 * n) : (state t).1 i = 0 := by
        have hb := ih.1 (t + 1) (by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
        have he := ih.2 t (by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
        rw [faraday, he, zero_sub, neg_eq_zero] at hb
        exact hb
      refine ⟨?_, fun t ht => by simpa [incoming] using edge t ht⟩
      intro t ht
      have he := edge (t + 1) (by omega)
      have hb := ih.1 t (by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
      rw [force, hb, mul_zero, zero_sub, mul_eq_zero] at he
      exact (mul_eq_zero.mp (neg_eq_zero.mp (he.resolve_left (hκ i)))).resolve_left (hm i.succ)
  have start : state 0 = x := by simp [state]
  have electric : x.1 = 0 := by
    funext i
    have h := (frontier i.succ).2 0 (by simp only [Fin.val_succ]; omega)
    simpa [start, incoming] using h
  have faces (i : Fin n) : (x.2 : Faces K n) i.castSucc = 0 := by
    have h := (frontier i.castSucc).1 0 (by simp only [Fin.val_castSucc]; omega)
    simpa only [start] using h
  have total := LinearMap.mem_ker.mp x.2.property
  rw [totalFlux_apply, Fin.sum_univ_castSucc] at total
  simp only [faces, Finset.sum_const_zero, zero_add] at total
  refine Prod.ext electric (Subtype.ext (funext fun j => ?_))
  exact Fin.lastCases total faces j

/-- Every free electric field is a mass-weighted magnetic difference. A
discrete antiderivative along the chain supplies its magnetic preimage. -/
theorem pathForce_surjective (κ : Edges K n) (m : Faces K n)
    (hκ : ∀ i, κ i ≠ 0) (hm : ∀ j, m j ≠ 0) : Function.Surjective (pathForce κ m) := by
  intro e
  let slope (k : ℕ) := if hk : k < n then e ⟨k, hk⟩ / κ ⟨k, hk⟩ else 0
  let potential (j : ℕ) := -∑ k ∈ Finset.range j, slope k
  refine ⟨fun j => potential j.val / m j, funext fun i => ?_⟩
  simp only [pathForce_apply, Fin.val_castSucc, Fin.val_succ]
  rw [mul_div_cancel₀ _ (hm i.castSucc), mul_div_cancel₀ _ (hm i.succ)]
  simp only [potential, Finset.sum_range_succ]
  rw [show -(∑ k ∈ Finset.range i.val, slope k) - -((∑ k ∈ Finset.range i.val, slope k) +
    slope i.val) = slope i.val by abel]
  simp [slope, i.isLt, mul_div_cancel₀ _ (hκ i)]

/-- Subtracting the stationary area-flux mode selects a preimage of zero
total flux whenever the total area is nonzero. -/
theorem pathForce_surjective_on_zero_flux (κ : Edges K n) (m : Faces K n)
    (hκ : ∀ i, κ i ≠ 0) (hm : ∀ j, m j ≠ 0) (area : totalFlux K n (fun j => (m j)⁻¹) ≠ 0) :
    Function.Surjective ((pathForce κ m).comp (totalFlux K n).ker.subtype) := by
  let areas : Faces K n := fun j => (m j)⁻¹
  have stationary : pathForce κ m areas = 0 := by
    funext i
    simp [areas, hm]
  intro e
  obtain ⟨b, hb⟩ := pathForce_surjective κ m hκ hm e
  let correction := (totalFlux K n b / totalFlux K n areas) • areas
  refine ⟨⟨b - correction, ?_⟩, ?_⟩
  · change totalFlux K n (b - correction) = 0
    rw [map_sub, show totalFlux K n correction = totalFlux K n b by
      dsimp only [correction]
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ area], sub_self]
  · change pathForce κ m (b - correction) = e
    simp only [map_sub, correction, map_smul, stationary, smul_zero, sub_zero, hb]

/-- Reported free-edge inverse masses from the exterior to the refined corner. -/
def pecInverseEdgeMass (K : Type*) [Field K] (n : ℕ) (i : Fin n) : K :=
  if i.val = 0 then 3 else if i.val + 1 = n then 3 / 2 else 2

/-- Inverse face areas for the right-isosceles wedge with at least two links. -/
def pecFaceMass (K : Type*) [Field K] (n : ℕ) (j : Fin (n + 1)) : K :=
  2 ^ min n (max 2 (j.val + 1))

theorem pecInverseEdgeMass_ne_zero [CharZero K] (i : Fin n) :
    pecInverseEdgeMass K n i ≠ 0 := by
  unfold pecInverseEdgeMass
  split
  · norm_num
  · split <;> norm_num

theorem pecFaceMass_ne_zero [CharZero K] (j : Fin (n + 1)) : pecFaceMass K n j ≠ 0 :=
  pow_ne_zero _ (by norm_num)

/-- The assembly obligations that identify copies of the two sector equations
in the global free-edge and face spaces. -/
structure Reflection (κ : Edges K n) (m : Faces K n) (H : B →ₗ[K] E) (C : E →ₗ[K] B) where
  electric : Edges K n →ₗ[K] E
  magnetic : Faces K n →ₗ[K] B
  force_copy : H.comp magnetic = electric.comp (pathForce κ m)
  curl_copy : C.comp electric = magnetic.comp (pathCurl K n)

namespace Reflection

variable {κ : Edges K n} {m : Faces K n} {H : B →ₗ[K] E} {C : E →ₗ[K] B}
variable (R : Reflection κ m H C)

/-- The force intertwining follows from the original global free-edge mass
equation, the two mass/force assembly identities on copies, and injectivity of
the global electric mass. The wedge side uses its explicit incidence transpose. -/
def ofMassIdentities (electric : Edges K n →ₗ[K] E) (magnetic : Faces K n →ₗ[K] B)
    (electricMass : Module.End K E) (rawForce : B →ₗ[K] E) (hκ : ∀ i, κ i ≠ 0)
    (injective : Function.Injective electricMass) (assembledForce : electricMass.comp H = rawForce)
    (massCopy : electricMass.comp electric = electric.comp (diagonal (fun i => (κ i)⁻¹)))
    (rawCopy : rawForce.comp magnetic = electric.comp ((pathCurlTranspose K n).comp (diagonal m)))
    (curlCopy : C.comp electric = magnetic.comp (pathCurl K n)) : Reflection κ m H C where
  electric := electric
  magnetic := magnetic
  curl_copy := curlCopy
  force_copy := by
    apply LinearMap.ext
    intro b
    apply injective
    change electricMass.comp H (magnetic b) = electricMass.comp electric (pathForce κ m b)
    rw [assembledForce, massCopy]
    exact (LinearMap.congr_fun rawCopy b).trans (congrArg electric
      (LinearMap.congr_fun (pathForce_mass_equation κ m hκ).symm b))

def lift : Sector K n →ₗ[K] (E × B) :=
  R.electric.prodMap (R.magnetic.comp (totalFlux K n).ker.subtype)

theorem generator_lift (x : Sector K n) :
    maxwell H C (R.lift x) = R.lift (sectorGenerator κ m x) := by
  refine Prod.ext (LinearMap.congr_fun R.force_copy (x.2 : Faces K n)) ?_
  change -C (R.electric x.1) = R.magnetic (-pathCurl K n x.1)
  rw [map_neg, show C (R.electric x.1) = R.magnetic (pathCurl K n x.1) from
    LinearMap.congr_fun R.curl_copy x.1]

theorem generator_power_lift (t : ℕ) (x : Sector K n) :
    (maxwell H C ^ t) (R.lift x) = R.lift ((sectorGenerator κ m ^ t) x) := by
  induction t with
  | zero => simp
  | succ t ih => simp only [pow_succ', Module.End.mul_apply, ih, R.generator_lift]

/-- The read and the generator identities already imply that the sector lift
is injective when all adjacent couplings are present. -/
theorem lift_injective (hκ : ∀ i, κ i ≠ 0) (hm : ∀ j, m j ≠ 0) (read : E × B →ₗ[K] K)
    (reads : read.comp R.lift = endpoint K n) : Function.Injective R.lift := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro x hx
  apply endpoint_moments_separate κ m hκ hm x
  intro t _
  rw [← reads, LinearMap.comp_apply, ← R.generator_power_lift, hx, map_zero, map_zero]

end Reflection

/-- The simultaneous homogeneous relative electric Gauss and magnetic total-flux data. -/
def homogeneous {G : Type*} [AddCommGroup G] [Module K G]
    (gauss : E →ₗ[K] G) (flux : B →ₗ[K] K) : Submodule K (E × B) :=
  gauss.ker.prod flux.ker

/-- The full relative charge annihilates the magnetic force when the original
mass equation and the transposed cochain identity hold. -/
theorem gauss_force_of_complex {G : Type*} [AddCommGroup G] [Module K G]
    (electricMass : Module.End K E) (magneticMass : Module.End K B)
    (relativeTranspose : E →ₗ[K] G) (curlTranspose force : B →ₗ[K] E)
    (massEquation : electricMass.comp force = curlTranspose.comp magneticMass)
    (complex : relativeTranspose.comp curlTranspose = 0) :
    (relativeTranspose.comp electricMass).comp force = 0 := by
  rw [LinearMap.comp_assoc, massEquation, ← LinearMap.comp_assoc, complex, LinearMap.zero_comp]

theorem Reflection.lift_mem_homogeneous {κ : Edges K n} {m : Faces K n}
    {H : B →ₗ[K] E} {C : E →ₗ[K] B} (R : Reflection κ m H C)
    (hκ : ∀ i, κ i ≠ 0) (hm : ∀ j, m j ≠ 0)
    {G : Type*} [AddCommGroup G] [Module K G] (gauss : E →ₗ[K] G) (flux : B →ₗ[K] K)
    (gaussForce : gauss.comp H = 0) (copyFlux : flux.comp R.magnetic = (8 : K) • totalFlux K n)
    (x : Sector K n) : R.lift x ∈ homogeneous gauss flux := by
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ := pathForce_surjective κ m hκ hm x.1
    change gauss (R.electric x.1) = 0
    rw [← hb, ← show H (R.magnetic b) = R.electric (pathForce κ m b) from
      LinearMap.congr_fun R.force_copy b]
    exact LinearMap.congr_fun gaussForce _
  · change flux (R.magnetic (x.2 : Faces K n)) = 0
    calc
      _ = (8 : K) • totalFlux K n (x.2 : Faces K n) := LinearMap.congr_fun copyFlux _
      _ = 0 := by rw [LinearMap.mem_ker.mp x.2.property, smul_zero]

/-- The midpoint balance conserves both global data for every state. -/
theorem midpoint_preserves_data {G : Type*} [AddCommGroup G] [Module K G]
    (gauss : E →ₗ[K] G) (flux : B →ₗ[K] K) (H : B →ₗ[K] E) (C : E →ₗ[K] B)
    (gaussForce : gauss.comp H = 0) (fluxCurl : flux.comp C = 0)
    (step : Module.End K (E × B)) (a : K)
    (balance : ∀ x, step x - x = a • maxwell H C (step x + x)) (x : E × B) :
    gauss (step x).1 = gauss x.1 ∧ flux (step x).2 = flux x.2 := by
  have eg := congrArg (fun z : E × B => gauss z.1) (balance x)
  have bg := congrArg (fun z : E × B => flux z.2) (balance x)
  change gauss ((step x).1 - x.1) = gauss (a • H _) at eg
  change flux ((step x).2 - x.2) = flux (a • -C _) at bg
  rw [map_sub, map_smul, show gauss (H _) = 0 from LinearMap.congr_fun gaussForce _,
    smul_zero] at eg
  rw [map_sub, map_smul, map_neg, show flux (C _) = 0 from LinearMap.congr_fun fluxCurl _,
    neg_zero, smul_zero] at bg
  exact ⟨sub_eq_zero.mp eg, sub_eq_zero.mp bg⟩

/-- Testing the global physical projection against lifted coarse functions
identifies its sector factor. Both original mass pairings acquire the same
factor eight, and Whitney injection commutes with the lifts. -/
theorem projection_on_reflected_sector [CharZero K] {F Q : Type*}
    [AddCommGroup F] [Module K F] [AddCommGroup Q] [Module K Q]
    (fineMass : LinearMap.BilinForm K F) (coarseMass : LinearMap.BilinForm K Q)
    (globalFineMass : LinearMap.BilinForm K E) (globalCoarseMass : LinearMap.BilinForm K B)
    (fineCopy : F →ₗ[K] E) (coarseCopy : Q →ₗ[K] B)
    (injectFine : Q →ₗ[K] F) (injectGlobal : B →ₗ[K] E)
    (projectFine : F →ₗ[K] Q) (projectGlobal : E →ₗ[K] B)
    (finePair : ∀ u v, globalFineMass (fineCopy u) (fineCopy v) = 8 * fineMass u v)
    (coarsePair : ∀ u v, globalCoarseMass (coarseCopy u) (coarseCopy v) = 8 * coarseMass u v)
    (injection : injectGlobal.comp coarseCopy = fineCopy.comp injectFine)
    (globalTest : ∀ v x, globalCoarseMass v (projectGlobal x) = globalFineMass (injectGlobal v) x)
    (sectorTest : ∀ v x, coarseMass v (projectFine x) = fineMass (injectFine v) x)
    (sectorImage : ∀ x, projectGlobal (fineCopy x) ∈ coarseCopy.range)
    (separates : coarseMass.SeparatingRight) :
    projectGlobal.comp fineCopy = coarseCopy.comp projectFine := by
  apply LinearMap.ext
  intro x
  obtain ⟨w, hw⟩ := sectorImage x
  change projectGlobal (fineCopy x) = coarseCopy (projectFine x)
  rw [← hw]
  apply congrArg coarseCopy
  apply sub_eq_zero.mp (separates _ ?_)
  intro v
  rw [map_sub, sub_eq_zero]
  apply mul_left_cancel₀ (by norm_num : (8 : K) ≠ 0)
  calc
    8 * coarseMass v w = globalCoarseMass (coarseCopy v) (coarseCopy w) := (coarsePair v w).symm
    _ = globalFineMass (injectGlobal (coarseCopy v)) (fineCopy x) := by rw [hw, globalTest]
    _ = 8 * fineMass (injectFine v) x := by
      rw [show injectGlobal (coarseCopy v) = fineCopy (injectFine v) from
        LinearMap.congr_fun injection v, finePair]
    _ = 8 * coarseMass v (projectFine x) := by rw [sectorTest]

/-- On the magnetic fiber, the physical signed sum over all patch children is
the negative of the unchanged exterior flux. -/
theorem patch_child_sum (b : ZeroFlux K n) :
    ∑ i : Fin n, (b : Faces K n) i.succ = -(b : Faces K n) 0 := by
  have total := LinearMap.mem_ker.mp b.property
  rw [totalFlux_apply, Fin.sum_univ_succ] at total
  exact eq_neg_of_add_eq_zero_right total

/-- On the homogeneous sector the two coarse face fluxes are negatives of
one another. Its independent physical coordinates are an electric projection
and the exterior face flux. -/
def coarseCoordinates (p : Edges K n →ₗ[K] K) : Sector K n →ₗ[K] K × K :=
  (p.comp (LinearMap.fst K (Edges K n) (ZeroFlux K n))).prod (endpoint K n)

theorem coarseCoordinates_surjective (hn : 0 < n) (p : Edges K n →ₗ[K] K)
    (onto : Function.Surjective p) : Function.Surjective (coarseCoordinates p) := by
  intro z
  obtain ⟨e, he⟩ := onto z.1
  refine ⟨(e, sectorCurl K n (fun _ => z.2)), Prod.ext he ?_⟩
  let first : Fin n := ⟨0, hn⟩
  change (outgoing (0 : Fin (n + 1)) (fun _ => z.2) - incoming 0 (fun _ => z.2)) = z.2
  rw [show outgoing (0 : Fin (n + 1)) (fun _ => z.2) = z.2 by
    change outgoing first.castSucc (fun _ => z.2) = _
    simp [outgoing]]
  simp [incoming]

theorem coarse_rank_on_sector {S : Type*} [AddCommGroup S] [Module K S] (hn : 0 < n)
    (p : Edges K n →ₗ[K] K) (onto : Function.Surjective p) (copied : K × K →ₗ[K] S)
    (independent : Function.Injective copied) (coarse : Sector K n →ₗ[K] S)
    (factor : coarse = copied.comp (coarseCoordinates p)) : Module.finrank K coarse.range = 2 := by
  rw [factor, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (coarseCoordinates_surjective hn p onto)),
    LinearMap.finrank_range_of_inj independent, Module.finrank_prod, Module.finrank_self]

namespace Reflection

variable {κ : Edges K n} {m : Faces K n} {H : B →ₗ[K] E} {C : E →ₗ[K] B}
variable (R : Reflection κ m H C) [FiniteDimensional K E] [FiniteDimensional K B] [CharZero K]

/-- The actual global midpoint map restricts to a sector midpoint map via the
generator identities. Its existence on the sector follows from invariance of
the lifted range, without an independent sector time-step hypothesis. -/
theorem exists_midpoint_lift (injective : Function.Injective R.lift)
    (step : Module.End K (E × B)) {a : K} (ha : a ≠ 0)
    (balance : ∀ z, step z - z = a • maxwell H C (step z + z)) :
    ∃ localStep : Module.End K (Sector K n),
      (∀ x, R.lift (localStep x) = step (R.lift x)) ∧
      ∀ x, localStep x - x = a • sectorGenerator κ m (localStep x + x) := by
  have invariant : R.lift.range ≤ R.lift.range.comap (maxwell H C) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (R.generator_lift x).symm⟩
  have stable := (midpoint_invariant_iff R.lift.range (maxwell H C) step ha balance).mpr invariant
  let restrict : Module.End K R.lift.range := step.restrict fun _ hx => stable hx
  let equiv := LinearEquiv.ofInjective R.lift injective
  let localStep := equiv.symm.toLinearMap.comp (restrict.comp equiv.toLinearMap)
  have copied (x : Sector K n) : R.lift (localStep x) = step (R.lift x) := by
    change (equiv (equiv.symm (restrict (equiv x))) : E × B) = _
    rw [equiv.apply_symm_apply]
    rfl
  refine ⟨localStep, copied, fun x => injective ?_⟩
  rw [map_sub, map_smul, ← R.generator_lift, map_add, copied, balance]

/-- The first `2n` global midpoint reads, including time zero, distinguish
all lifted sector coordinates at every nonzero half-duration. -/
theorem midpoint_prefix_injective (hκ : ∀ i, κ i ≠ 0) (hm : ∀ j, m j ≠ 0)
    (read : E × B →ₗ[K] K) (reads : read.comp R.lift = endpoint K n)
    (step : Module.End K (E × B)) {a : K} (ha : a ≠ 0)
    (balance : ∀ z, step z - z = a • maxwell H C (step z + z)) :
    Function.Injective ((prefixObservation read step (2 * n)).comp R.lift) := by
  obtain ⟨localStep, copied, localBalance⟩ :=
    R.exists_midpoint_lift (R.lift_injective hκ hm read reads) step ha balance
  have powers (t : ℕ) (x : Sector K n) : R.lift ((localStep ^ t) x) = (step ^ t) (R.lift x) := by
    induction t with
    | zero => simp
    | succ t ih => simp only [pow_succ', Module.End.mul_apply, copied, ih]
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro x hx
  have localHidden : x ∈ (prefixObservation (endpoint K n) localStep
      (Module.finrank K (Sector K n))).ker := by
    rw [sector_finrank]
    apply LinearMap.mem_ker.mpr
    funext t
    change endpoint K n ((localStep ^ t.val) x) = 0
    rw [← reads, LinearMap.comp_apply, powers]
    exact congrFun hx t
  rw [prefixObservation_ker_finrank_eq,
    midpoint_observation_kernel_eq _ _ _ ha localBalance, mem_temporalObservation_ker] at localHidden
  exact endpoint_moments_separate κ m hκ hm x fun t _ => localHidden t

/-- Every prefix through the first `2n` reads has independent rows on the
sector. The full prefix is a square injective map; shorter prefixes are its
coordinate projections. -/
theorem midpoint_prefix_surjective (hκ : ∀ i, κ i ≠ 0) (hm : ∀ j, m j ≠ 0)
    (read : E × B →ₗ[K] K) (reads : read.comp R.lift = endpoint K n)
    (step : Module.End K (E × B)) {a : K} (ha : a ≠ 0)
    (balance : ∀ z, step z - z = a • maxwell H C (step z + z))
    {length : ℕ} (hle : length ≤ 2 * n) :
    Function.Surjective ((prefixObservation read step length).comp R.lift) := by
  have dims : Module.finrank K (Sector K n) = Module.finrank K (Fin (2 * n) → K) := by
    rw [sector_finrank, Module.finrank_pi, Fintype.card_fin]
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp
    (R.midpoint_prefix_injective hκ hm read reads step ha balance)
  intro values
  let extend (j : Fin (2 * n)) := if hj : j.val < length then values ⟨j.val, hj⟩ else 0
  obtain ⟨x, hx⟩ := onto extend
  refine ⟨x, funext fun i => ?_⟩
  have atIndex := congrFun hx (i.castLE hle)
  simpa [extend, i.isLt] using atIndex

/-- On the sector itself, the additional exposure is exactly `2n-2` once
the two independent coarse coordinates and the full prefix are present. -/
theorem exact_sector_exposure {S : Type*} [AddCommGroup S] [Module K S] (hn : 0 < n)
    (hκ : ∀ i, κ i ≠ 0) (hm : ∀ j, m j ≠ 0) (p : Edges K n →ₗ[K] K)
    (onto : Function.Surjective p) (coarse : E × B →ₗ[K] S) (copied : K × K →ₗ[K] S)
    (independent : Function.Injective copied)
    (coarseCopy : coarse.comp R.lift = copied.comp (coarseCoordinates p))
    (read : E × B →ₗ[K] K) (reads : read.comp R.lift = endpoint K n)
    (step : Module.End K (E × B)) {a : K} (ha : a ≠ 0)
    (balance : ∀ z, step z - z = a • maxwell H C (step z + z)) :
    RemeshingObservationMemory.futureExposure (coarse.comp R.lift)
      ((prefixObservation read step (2 * n)).comp R.lift) = 2 * n - 2 := by
  have full := R.midpoint_prefix_injective hκ hm read reads step ha balance
  have joint : Function.Injective ((coarse.comp R.lift).prod
      ((prefixObservation read step (2 * n)).comp R.lift)) :=
    fun _ _ same => full (congrArg Prod.snd same)
  have rank := RemeshingObservationMemory.future_exposure_add_current_rank (coarse.comp R.lift)
    ((prefixObservation read step (2 * n)).comp R.lift)
  rw [coarse_rank_on_sector hn p onto copied independent _ coarseCopy,
    LinearMap.finrank_range_of_inj joint, sector_finrank] at rank
  omega

/-- On the entire homogeneous global fiber, a current physical projection
which factors through the two sector coordinates needs at least `length-2`
additional independent scalars for the first `length ≤ 2n` midpoint reads.
Taking `length = 2n` gives the reusable lower bound `2n-2`. -/
theorem memory_lower_bound {G S A : Type*} [AddCommGroup G] [Module K G]
    [AddCommGroup S] [Module K S] [AddCommGroup A] [Module K A]
    (hκ : ∀ i, κ i ≠ 0) (hm : ∀ j, m j ≠ 0) (gauss : E →ₗ[K] G) (flux : B →ₗ[K] K)
    (gaussForce : gauss.comp H = 0) (copyFlux : flux.comp R.magnetic = (8 : K) • totalFlux K n)
    (p : Edges K n →ₗ[K] K) (coarse : E × B →ₗ[K] S) (copied : K × K →ₗ[K] S)
    (coarseCopy : coarse.comp R.lift = copied.comp (coarseCoordinates p))
    (read : E × B →ₗ[K] K) (reads : read.comp R.lift = endpoint K n)
    (step : Module.End K (E × B)) {a : K} (ha : a ≠ 0)
    (balance : ∀ z, step z - z = a • maxwell H C (step z + z)) {length : ℕ} (hle : length ≤ 2 * n)
    (memory : E × B →ₗ[K] A)
    (sufficient : homogeneous gauss flux ⊓ (coarse.prod memory).ker ≤
      (prefixObservation read step length).ker) :
    length - 2 ≤ Module.finrank K memory.range := by
  let encoder := (coarseCoordinates p).prod (memory.rangeRestrict.comp R.lift)
  let future := (prefixObservation read step length).comp R.lift
  have inclusion : encoder.ker ≤ future.ker := by
    intro x hx
    have coords : coarseCoordinates p x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have aux : memory (R.lift x) = 0 :=
      congrArg Subtype.val (congrArg Prod.snd (LinearMap.mem_ker.mp hx))
    apply sufficient
    refine ⟨R.lift_mem_homogeneous hκ hm gauss flux gaussForce copyFlux x, ?_⟩
    rw [LinearMap.ker_prod]
    refine ⟨?_, aux⟩
    change coarse.comp R.lift x = 0
    rw [coarseCopy, LinearMap.comp_apply, coords, map_zero]
  obtain ⟨decode, factor⟩ := ExclusionCompleteness.exists_factor_of_ker_le encoder future inclusion
  have onto := R.midpoint_prefix_surjective hκ hm read reads step ha balance hle
  have decodeOnto : Function.Surjective decode := by
    intro z
    obtain ⟨x, hx⟩ := onto z
    exact ⟨encoder x, (LinearMap.congr_fun factor x).trans hx⟩
  have bound := LinearMap.finrank_le_finrank_of_surjective decodeOnto
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin] at bound
  omega

end Reflection

/-- Unit duration and the report's concrete diagonal weights. The full
relative Gauss/total-flux fiber has reusable future exposure at least
`2n-2` under the displayed global assembly and physical projection equations.
For `n ≥ 2` the fine patch in the reflected construction has `8n` faces. -/
theorem pec_unit_step_exposure {G S : Type*} [AddCommGroup G] [Module K G]
    [AddCommGroup S] [Module K S] [FiniteDimensional K E] [FiniteDimensional K B] [CharZero K]
    {H : B →ₗ[K] E} {C : E →ₗ[K] B}
    (R : Reflection (pecInverseEdgeMass K n) (pecFaceMass K n) H C)
    (gauss : E →ₗ[K] G) (flux : B →ₗ[K] K) (gaussForce : gauss.comp H = 0)
    (copyFlux : flux.comp R.magnetic = (8 : K) • totalFlux K n)
    (p : Edges K n →ₗ[K] K) (coarse : E × B →ₗ[K] S) (copied : K × K →ₗ[K] S)
    (coarseCopy : coarse.comp R.lift = copied.comp (coarseCoordinates p))
    (read : E × B →ₗ[K] K) (reads : read.comp R.lift = endpoint K n)
    (step : Module.End K (E × B))
    (balance : ∀ z, step z - z = (1 / 2 : K) • maxwell H C (step z + z)) :
    2 * n - 2 ≤ RemeshingObservationMemory.futureExposure
      (coarse.comp (homogeneous gauss flux).subtype)
      ((temporalObservation read step).comp (homogeneous gauss flux).subtype) := by
  let W := homogeneous gauss flux
  let source := coarse.comp W.subtype
  let orbit := temporalObservation read step
  let future := orbit.comp W.subtype
  obtain ⟨select, enough⟩ := RemeshingObservationMemory.exists_rank_minimal_memory source future
  let memory := select.comp orbit
  have sufficient : W ⊓ (coarse.prod memory).ker ≤ (prefixObservation read step (2 * n)).ker := by
    rintro z ⟨hw, hz⟩
    have hidden : (⟨z, hw⟩ : W) ∈ (source.prod (select.comp future)).ker := hz
    have hall : z ∈ orbit.ker := enough hidden
    apply LinearMap.mem_ker.mpr
    funext t
    exact congrFun (LinearMap.mem_ker.mp hall) t.val
  have bound := R.memory_lower_bound pecInverseEdgeMass_ne_zero pecFaceMass_ne_zero gauss flux
    gaussForce copyFlux p coarse copied coarseCopy read reads step (by norm_num) balance
    (le_refl (2 * n)) memory sufficient
  have capacity := Submodule.finrank_le memory.range
  rw [Module.finrank_pi, Fintype.card_fin] at capacity
  exact bound.trans capacity

namespace Controls

def brokenLinks : Edges ℚ 2 := ![0, 1]

/-- With the interface inverse-mass coupling set to zero, a nonzero terminal
flux dipole remains on the homogeneous fiber and has zero exterior response
at every generator power, even though the interior link still couples. -/
theorem broken_interface_hidden :
    ∃ x : Sector ℚ 2, x ≠ 0 ∧
      (∀ p : Edges ℚ 2 →ₗ[ℚ] ℚ, coarseCoordinates p x = 0) ∧
      ∀ t, endpoint ℚ 2 ((sectorGenerator brokenLinks (fun _ => 1) ^ t) x) = 0 := by
  let b : Faces ℚ 2 := ![0, 1, -1]
  have total : totalFlux ℚ 2 b = 0 := by
    change ∑ j : Fin 3, b j = 0
    rw [Fin.sum_univ_three]
    decide +kernel
  let x : Sector ℚ 2 := (0, ⟨b, total⟩)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro zero
    have value := congrArg (fun z : Sector ℚ 2 => (z.2 : Faces ℚ 2) 1) zero
    exact one_ne_zero (value : (1 : ℚ) = 0)
  · intro p
    exact Prod.ext (map_zero p) rfl
  · let J := sectorGenerator brokenLinks (fun _ => 1)
    have stays (t : ℕ) : ((J ^ t) x).1 0 = 0 ∧ endpoint ℚ 2 ((J ^ t) x) = 0 := by
      induction t with
      | zero => exact ⟨rfl, rfl⟩
      | succ t ih =>
        rw [pow_succ', Module.End.mul_apply]
        constructor
        · change (0 : ℚ) * _ = 0
          exact zero_mul _
        · change -(((J ^ t) x).1 0 - 0) = 0
          rw [ih.1, sub_self, neg_zero]
    exact fun t => (stays t).2

/-- The last two patch faces receive the signed, globally scaled flux dipole
at depth two. -/
def terminalPulse : Sector ℚ 2 :=
  (0, ⟨![0, 1 / 16, -(1 / 16)], by
    change totalFlux ℚ 2 ![0, 1 / 16, -(1 / 16)] = 0
    decide +kernel⟩)

/-- A rational solution of the two-link midpoint equations for `terminalPulse`. -/
def pulseSuccessor : Sector ℚ 2 :=
  (![-3 / 94, 33 / 188], ⟨![3 / 188, -31 / 752, 19 / 752], by
    change totalFlux ℚ 2 ![3 / 188, -31 / 752, 19 / 752] = 0
    decide +kernel⟩)

/-- At depth two the initially hidden pulse has eight-copy original energy
`1/4`. The unit-step equations admit the displayed solution and force the
signed exterior flux `3/188` for every solution. -/
theorem terminal_pulse_unit_step :
    let J := sectorGenerator (pecInverseEdgeMass ℚ 2) (pecFaceMass ℚ 2)
    (∀ p : Edges ℚ 2 →ₗ[ℚ] ℚ, coarseCoordinates p terminalPulse = 0) ∧
    8 * (∑ j, pecFaceMass ℚ 2 j * (terminalPulse.2.val j) ^ 2) = 1 / 4 ∧
    pulseSuccessor - terminalPulse = (1 / 2 : ℚ) • J (pulseSuccessor + terminalPulse) ∧
    ∀ y, y - terminalPulse = (1 / 2 : ℚ) • J (y + terminalPulse) → endpoint ℚ 2 y = 3 / 188 := by
  refine ⟨fun p => Prod.ext (map_zero p) rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro y balance
  let e := y.1
  let b := y.2.val
  have e₀ := congrArg (fun z : Sector ℚ 2 => z.1 0) balance
  have e₁ := congrArg (fun z : Sector ℚ 2 => z.1 1) balance
  have b₀ := congrArg (fun z : Sector ℚ 2 => z.2.val 0) balance
  have b₁ := congrArg (fun z : Sector ℚ 2 => z.2.val 1) balance
  have b₂ := congrArg (fun z : Sector ℚ 2 => z.2.val 2) balance
  change e 0 - 0 = (1 / 2 : ℚ) * (3 * (4 * (b 0 + 0) - 4 * (b 1 + 1 / 16))) at e₀
  change e 1 - 0 = (1 / 2 : ℚ) * (3 / 2 * (4 * (b 1 + 1 / 16) - 4 * (b 2 + -(1 / 16)))) at e₁
  change b 0 - 0 = (1 / 2 : ℚ) * -((e 0 + 0) - 0) at b₀
  change b 1 - 1 / 16 = (1 / 2 : ℚ) * -((e 1 + 0) - (e 0 + 0)) at b₁
  change b 2 - -(1 / 16) = (1 / 2 : ℚ) * -(0 - (e 1 + 0)) at b₂
  change b 0 = 3 / 188
  linarith only [e₀, e₁, b₀, b₁, b₂]

end Controls

end Max.RemeshingMidpointChainObservability

/-- info: 'Max.RemeshingMidpointChainObservability.endpoint_moments_separate' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.endpoint_moments_separate

/-- info: 'Max.RemeshingMidpointChainObservability.pathForce_surjective_on_zero_flux' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.pathForce_surjective_on_zero_flux

/-- info: 'Max.RemeshingMidpointChainObservability.Reflection.ofMassIdentities' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.Reflection.ofMassIdentities

/-- info: 'Max.RemeshingMidpointChainObservability.Reflection.lift_mem_homogeneous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.Reflection.lift_mem_homogeneous

/-- info: 'Max.RemeshingMidpointChainObservability.projection_on_reflected_sector' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.projection_on_reflected_sector

/-- info: 'Max.RemeshingMidpointChainObservability.Reflection.exists_midpoint_lift' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.Reflection.exists_midpoint_lift

/-- info: 'Max.RemeshingMidpointChainObservability.Reflection.midpoint_prefix_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.Reflection.midpoint_prefix_injective

/-- info: 'Max.RemeshingMidpointChainObservability.Reflection.exact_sector_exposure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.Reflection.exact_sector_exposure

/-- info: 'Max.RemeshingMidpointChainObservability.Reflection.memory_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.Reflection.memory_lower_bound

/-- info: 'Max.RemeshingMidpointChainObservability.pec_unit_step_exposure' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.pec_unit_step_exposure

/-- info: 'Max.RemeshingMidpointChainObservability.Controls.broken_interface_hidden' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.Controls.broken_interface_hidden

/-- info: 'Max.RemeshingMidpointChainObservability.Controls.terminal_pulse_unit_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingMidpointChainObservability.Controls.terminal_pulse_unit_step
