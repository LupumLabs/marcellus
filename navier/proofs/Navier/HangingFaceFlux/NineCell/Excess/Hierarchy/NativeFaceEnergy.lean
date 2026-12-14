import Navier.HangingFaceFlux.NineCell.Excess.Hierarchy.FaceLift
import Navier.HangingFaceFlux.NineCell.Excess.RelativeCurl.Face
import Navier.HangingFaceFlux.NineCell.Excess.RelativeCurl.NativeBubble

/-! Physical energy of the cyclic face lift on two split parents. Native quarters
use row-major order and all native edge integrals point along a positive axis. -/

namespace Navier.HangingFaceFlux.NineCell.Excess.Hierarchy

open Octree Octree.Excess.RelativeCurl

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons

@[local simp] private theorem fin4_two (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[local simp] private theorem fin4_three (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

/-- Interchange the last two quarters to pass between row-major and cyclic order. -/
def cycleOrder (g : Fin 4 → ℚ) : Fin 4 → ℚ := ![g 0, g 1, g 3, g 2]

/-- Signed change of edge coordinates from an oriented cycle to the native
radial integrals along `p,p,q,q`. -/
def nativeEdges (b : Fin 4 → ℚ) : Fin 4 → ℚ := ![b 3, -b 1, b 0, -b 2]

theorem nativeEdges_circulation (b : Fin 4 → ℚ) :
    radialCirculation (nativeEdges b) = cycleOrder (cycleFlux b) := by
  funext i
  fin_cases i <;> norm_num [radialCirculation, radialColumn, cycleOrder, cycleFlux,
    nativeEdges, Fin.sum_univ_four] <;> ring

/-- The energy-controlled edge integrals for row-major normal data and child side `h`. -/
def stableRadialLift (h : ℚ) (g : Fin 4 → ℚ) : Fin 4 → ℚ :=
  nativeEdges (cycleFlow (fun i => h ^ 2 * cycleOrder g i))

private theorem sum_cycleOrder (g : Fin 4 → ℚ) : ∑ i, cycleOrder g i = ∑ i, g i := by
  simp [cycleOrder, Fin.sum_univ_four]
  ring

theorem stableRadialLift_circulation (h : ℚ) (g : Fin 4 → ℚ) (hg : ∑ i, g i = 0) :
    radialCirculation (stableRadialLift h g) = fun i => h ^ 2 * g i := by
  rw [stableRadialLift, nativeEdges_circulation, cycleFlow_right_inverse _
    (by rw [← Finset.mul_sum, sum_cycleOrder, hg, mul_zero])]
  funext i
  fin_cases i <;> rfl

theorem stableRadialLift_onChild (B : Cube) (t : Fin 3) (e : Fin 2) (g : Fin 4 → ℚ)
    (hg : ∑ i, g i = 0) (b : ChildBits) (hb : b t = e) :
    curlNormal (side (RepairGeometry.childAt B b))
      (radialLines t e (stableRadialLift (side B / 2) g) b) t e =
      g (quarterIx (b (p t)) (b (q t))) := by
  rw [curlNormal, radial_circulation_onFace t e _ b hb, stableRadialLift_circulation _ _ hg,
    side_childAt]
  field_simp [show side B ≠ 0 by unfold side; positivity]

private def sixFaces (f : Fin 3 → Fin 2 → ℚ) : Fin 6 → ℚ :=
  ![f 0 0, f 0 1, f 1 0, f 1 1, f 2 0, f 2 1]

private theorem sixFaces_faceIx (f : Fin 3 → Fin 2 → ℚ) (t : Fin 3) (e : Fin 2) :
    sixFaces f (faceIx t e) = f t e := by fin_cases t <;> fin_cases e <;> rfl

private def bitsIn (K c : Cube) : ChildBits := fun t => ⟨bitOf K c t % 2, Nat.mod_lt _ (by decide)⟩

private theorem bitsIn_child (K : Cube) (x y z : Fin 2) :
    bitsIn K (K.child x y z) = ![x, y, z] := by
  funext t
  apply Fin.ext
  fin_cases t <;> simp [bitsIn, bitOf, Cube.child] <;> omega

/-- The actual positive-coordinate curl normals, extended by zero off this
parent's eight children. -/
def radialField (K : Cube) (t : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ) : Flux := fun c =>
  if c ∈ K.children then sixFaces (curlNormal (side c) (radialLines t e β (bitsIn K c))) else 0

theorem radialField_onChild (K : Cube) (t : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ)
    (b : ChildBits) (s : Fin 3) (f : Fin 2) :
    radialField K t e β (RepairGeometry.childAt K b) (faceIx s f) =
      curlNormal (side (RepairGeometry.childAt K b)) (radialLines t e β b) s f := by
  have hb : bitsIn K (RepairGeometry.childAt K b) = b := by
    rw [RepairGeometry.childAt, bitsIn_child]
    funext j
    fin_cases j <;> rfl
  rw [radialField, if_pos (RepairGeometry.mem_children_iff.mpr ⟨b, rfl⟩), sixFaces_faceIx, hb]

/-- The six stored face coordinates include exactly the prescribed normal on
each of the four interface quarters. -/
theorem radialField_stable_interface (K : Cube) (t : Fin 3) (e : Fin 2) (g : Fin 4 → ℚ)
    (hg : ∑ i, g i = 0) (b : ChildBits) (hb : b t = e) :
    radialField K t e (stableRadialLift (side K / 2) g)
      (RepairGeometry.childAt K b) (faceIx t e) = g (quarterIx (b (p t)) (b (q t))) := by
  rw [radialField_onChild, stableRadialLift_onChild K t e g hg b hb]

/-- All outer parent faces other than the chosen interface carry zero
normal, for every choice of radial integrals. -/
theorem radialField_other_parent_face (K : Cube) (t s : Fin 3) (e : Fin 2)
    (β : Fin 4 → ℚ) (b : ChildBits) (hs : s ≠ t ∨ b s ≠ e) :
    radialField K t e β (RepairGeometry.childAt K b) (faceIx s (b s)) = 0 := by
  rw [radialField_onChild, curlNormal, radial_circulation_otherFace t s e β b hs, zero_div]

private theorem circulation_conservative (a : CellLines) :
    ∑ t : Fin 3, (circulation a t 1 - circulation a t 0) = 0 := by
  simp [Fin.sum_univ_three, circulation, traceLine, p, q]
  ring

/-- The actual child normals obey the strong internal face ties and the
eight local conservation equations on either parent. -/
theorem radialField_native_parent (K : Cube) (t : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ) :
    Strong (K.l+1) K.children (radialField K t e β) ∧
      Sourceless K.children (radialField K t e β) := by
  constructor
  · intro C hC M hM s f hadj
    obtain ⟨b, rfl⟩ := RepairGeometry.mem_children_iff.mp hC
    obtain ⟨c, rfl⟩ := RepairGeometry.mem_children_iff.mp hM
    obtain ⟨he, hc, htan⟩ := (onFace_children_iff K b c s f).mp hadj
    have he' : 1 - f = 1 - c s := congrArg (1 - ·) (he.trans hc.symm)
    have tie (d k : Fin 2) :
        traceLine (radialLines t e β b) s f d k = traceLine (radialLines t e β c) s (1-f) d k :=
      calc
        _ = traceLine (radialLines t e β b) s (1-b s) d k := by rw [he]
        _ = traceLine (radialLines t e β c) s (1-c s) d k :=
          radial_traceLine_internal t s e β b c (fun r hr => (htan r hr).symm) d k
        _ = _ := by rw [he']
    simp only [radialField_onChild, curlNormal, side_childAt, circulation, tie]
  · intro C hC
    obtain ⟨b, rfl⟩ := RepairGeometry.mem_children_iff.mp hC
    simp only [radialField_onChild, curlNormal, ← sub_div, ← Finset.sum_div,
      circulation_conservative, zero_div]

private def integratedMass (a : CellLines) : ℚ := cellSq (sixFaces (circulation a))

private theorem child_energy (a : CellLines) {h : ℚ} (hh : h ≠ 0) :
    h ^ 3 * cellSq (sixFaces (curlNormal h a)) = integratedMass a / h := by
  simp only [cellSq, integratedMass, sixFaces_faceIx, curlNormal, Fin.sum_univ_three]
  field_simp

private def halfGram (β : Fin 4 → ℚ) : ℚ :=
  (4 * (∑ i, (β i) ^ 2) - 2 * (β 2 - β 3) * (β 0 - β 1)) / 3

/-- All eight actual child RT₀ masses on one parent, in units of inverse
child side. The mixed entries retain the orientation of the four hats. -/
private theorem integrated_halfGram (t : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ) :
    ∑ z : Fin 2, ∑ y : Fin 2, ∑ x : Fin 2, integratedMass (radialLines t e β ![x,y,z]) =
      halfGram β := by
  fin_cases t <;> fin_cases e <;>
    simp (config := {decide := true}) [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four,
      integratedMass, cellSq, sixFaces_faceIx, circulation, traceLine, radialLines, p, q,
      radialP, radialQ, halfGram] <;>
    ring

private theorem radialField_energy (K : Cube) (t : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ) :
    energy K.children (radialField K t e β) 0 = halfGram β / (side K / 2) := by
  have hnode (x y z : Fin 2) : K.child x y z ∈ K.children :=
    RepairGeometry.mem_children_iff.mpr ⟨![x,y,z], rfl⟩
  have hs (x y z : Fin 2) : side (K.child x y z) = side K / 2 :=
    side_childAt K ![x,y,z]
  have hh : side K / 2 ≠ 0 := by unfold side; positivity
  have cell (x y z : Fin 2) :
      side (K.child x y z) ^ 3 *
        cellSq (fun f => radialField K t e β (K.child x y z) f - 0) =
          integratedMass (radialLines t e β ![x,y,z]) / (side K / 2) := by
    simp only [radialField, hnode, if_true, hs, bitsIn_child, sub_zero]
    exact child_energy _ hh
  rw [← integrated_halfGram t e β]
  simp only [energy, Cube.children, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Pi.zero_apply, cell, Fin.sum_univ_two]
  ring

/-- Physical mass on the eight actual children on each side of the shared face. -/
def twoParentEnergy (K L : Cube) (t : Fin 3) (e : Fin 2) (β : Fin 4 → ℚ) : ℚ :=
  energy K.children (radialField K t e β) 0 + energy L.children (radialField L t (1-e) β) 0

/-- The sum of the two parent contributions is the original octree energy
of the single supported field on the concatenated sixteen-child patch. -/
theorem twoParentEnergy_eq_octree {K L : Cube} {t : Fin 3} {e : Fin 2}
    (adj : K.across t e = some L) (β : Fin 4 → ℚ) :
    twoParentEnergy K L t e β = energy (K.children ++ L.children)
      (radialField K t e β + radialField L t (1-e) β) 0 := by
  have disj {c : Cube} (hk : c ∈ K.children) (hl : c ∈ L.children) : False := by
    obtain ⟨x, hx⟩ := RepairGeometry.mem_children_iff.mp hk
    obtain ⟨y, hy⟩ := RepairGeometry.mem_children_iff.mp hl
    have h := congrArg (fun C : Cube => C.idx t) (hx.symm.trans hy)
    simp only [RepairGeometry.childAt_idx] at h
    have ha := (RepairGeometry.across_indices adj).1
    have := (x t).isLt
    have := (y t).isLt
    split_ifs at ha <;> omega
  have field_eq {leaves : List Cube} {u v : Flux} (agree : ∀ c ∈ leaves, u c = v c) :
      energy leaves u 0 = energy leaves v 0 :=
    congrArg List.sum (List.map_congr_left fun c hc => by rw [agree c hc])
  rw [twoParentEnergy, show ∀ u : Flux, energy (K.children ++ L.children) u 0 =
    energy K.children u 0 + energy L.children u 0 by intro u; simp [energy]]
  congr 1
  · apply field_eq
    intro c hc
    rw [Pi.add_apply, show radialField L t (1-e) β c = 0 from if_neg (disj hc), add_zero]
  · apply field_eq
    intro c hc
    rw [Pi.add_apply, show radialField K t e β c = 0 from if_neg (fun h => disj h hc), zero_add]

/-- The exact physical Gram identity for arbitrary positive-axis edge integrals.
The two face-circulation contributions and the four edge contributions use
the same child side on both parents. -/
theorem twoParentEnergy_identity {K L : Cube} {t : Fin 3} {e : Fin 2}
    (adj : K.across t e = some L) (β : Fin 4 → ℚ) :
    (side K / 2) * twoParentEnergy K L t e β =
      (4/3 : ℚ) * (∑ i, (β i)^2) + (2/3 : ℚ) * ∑ i, (radialCirculation β i)^2 := by
  have same : side L = side K := by simp only [side, (Cube.across_spec adj).1]
  have hh : side K / 2 ≠ 0 := by unfold side; positivity
  rw [twoParentEnergy, radialField_energy, radialField_energy, same, ← add_div,
    mul_div_cancel₀ _ hh]
  simp [halfGram, radialCirculation, radialColumn, Fin.sum_univ_four]
  ring

private theorem stableRadialLift_coefficients (h : ℚ) (g : Fin 4 → ℚ) :
    (∑ i, (stableRadialLift h g i)^2) ≤ (1/2 : ℚ) * ((h^2)^2 * ∑ i, (g i)^2) := by
  have hedge (b : Fin 4 → ℚ) : ∑ i, (nativeEdges b i)^2 = ∑ i, (b i)^2 := by
    simp [nativeEdges, Fin.sum_univ_four]
    ring
  have horder : ∑ i, (cycleOrder g i)^2 = ∑ i, (g i)^2 := by
    simp [cycleOrder, Fin.sum_univ_four]
    ring
  rw [stableRadialLift, hedge]
  calc
    _ ≤ (1/2 : ℚ) * ∑ i, (h^2 * cycleOrder g i)^2 := cycleFlow_cost _
    _ = _ := by simp only [mul_pow, ← Finset.mul_sum, horder]

/-- The raw cyclic lift already satisfies the stronger local mass bound
of four thirds on the sixteen actual children. -/
theorem stableRadialLift_energy {K L : Cube} {t : Fin 3} {e : Fin 2}
    (adj : K.across t e = some L) (g : Fin 4 → ℚ) (hg : ∑ i, g i = 0) :
    let h := side K / 2
    twoParentEnergy K L t e (stableRadialLift h g) ≤ (4/3 : ℚ) * (h^3 * ∑ i, (g i)^2) := by
  let h := side K / 2
  have hh : 0 < h := by dsimp [h, side]; positivity
  have hmass := twoParentEnergy_identity adj (stableRadialLift h g)
  change h * twoParentEnergy K L t e (stableRadialLift h g) = _ at hmass
  apply le_of_mul_le_mul_left _ hh
  rw [hmass, stableRadialLift_circulation h g hg]
  simp only [mul_pow, ← Finset.mul_sum]
  calc
    _ ≤ (4/3 : ℚ) * ((1/2 : ℚ) * ((h^2)^2 * ∑ i, (g i)^2)) +
        (2/3 : ℚ) * ((h^2)^2 * ∑ i, (g i)^2) := by
      gcongr
      exact stableRadialLift_coefficients h g
    _ = _ := by dsimp only [h]; ring

/-- The ambient representative carries the prescribed row-major trace and its
squared norm is the octree's two child-list energies. Projecting off the supported
trace kernel preserves these four normals and supplies the eight-thirds budget. -/
theorem harmonic_native_lift_cost {K L : Cube} {t : Fin 3} {e : Fin 2}
    (adj : K.across t e = some L) (g : Fin 4 → ℚ) (hg : ∑ i, g i = 0)
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (S U : Submodule ℝ X) [U.HasOrthogonalProjection]
    (T : X →ₗ[ℝ] (Fin 4 → ℝ)) (kernel_eq : U = S ⊓ T.ker) {x : X} (hx : x ∈ S)
    (trace : T x = fun i => (g i : ℝ))
    (mass : ‖x‖ ^ 2 = (twoParentEnergy K L t e (stableRadialLift (side K / 2) g) : ℝ)) :
    let q := x - U.starProjection x
    q ∈ S ∧ T q = (fun i => (g i : ℝ)) ∧ q ∈ Uᗮ ∧ ‖q‖ ^ 2 ≤
      (8/3 : ℝ) * (((side K / 2)^3 * ∑ i, (g i)^2 : ℚ) : ℝ) := by
  obtain ⟨hq, ht, ho, hn, _⟩ := harmonic_face_lift S U T kernel_eq hx
  rw [mass] at hn
  refine ⟨hq, ht.trans trace, ho, hn.trans ?_⟩
  have hc := stableRadialLift_energy adj g hg
  dsimp only at hc
  rw [show (8/3 : ℝ) = ((8/3 : ℚ) : ℝ) by norm_num, ← Rat.cast_mul, Rat.cast_le]
  exact hc.trans (mul_le_mul_of_nonneg_right (by norm_num : (4/3 : ℚ) ≤ 8/3)
    (mul_nonneg (by unfold side; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-- On row-major data `(1,-1,2,-2)` the three-edge right inverse exceeds
the historical physical budget. Both exact masses scale with the child volume. -/
theorem three_edge_lift_control {K L : Cube} {t : Fin 3} {e : Fin 2}
    (adj : K.across t e = some L) :
    let g : Fin 4 → ℚ := ![1,-1,2,-2]
    let h := side K / 2
    twoParentEnergy K L t e (radialLift (side K) g) = (88/3 : ℚ) * h^3 ∧
      twoParentEnergy K L t e (stableRadialLift h g) = 13 * h^3 ∧
      (8/3 : ℚ) * (h^3 * ∑ i, (g i)^2) < twoParentEnergy K L t e (radialLift (side K) g) := by
  let g : Fin 4 → ℚ := ![1,-1,2,-2]
  let h := side K / 2
  have hp : 0 < h := by dsimp [h, side]; positivity
  have same : side L = side K := by simp only [side, (Cube.across_spec adj).1]
  have parent : side K = 2*h := by dsimp [h]; ring
  have mass (β : Fin 4 → ℚ) : h * twoParentEnergy K L t e β = 2 * halfGram β := by
    rw [twoParentEnergy, radialField_energy, radialField_energy, same]
    change h * (halfGram β / h + halfGram β / h) = _
    field_simp
    ring
  have old : twoParentEnergy K L t e (radialLift (side K) g) = (88/3 : ℚ) * h^3 := by
    apply mul_left_cancel₀ hp.ne'
    rw [mass, parent]
    norm_num [g, radialLift, halfGram, Fin.sum_univ_four]
    ring
  have newLift : twoParentEnergy K L t e (stableRadialLift h g) = 13 * h^3 := by
    apply mul_left_cancel₀ hp.ne'
    rw [mass]
    norm_num [g, stableRadialLift, nativeEdges, cycleFlow, cycleOrder, halfGram, Fin.sum_univ_four]
    ring
  refine ⟨old, newLift, ?_⟩
  change (8/3 : ℚ) * (h^3 * ∑ i, (g i)^2) < twoParentEnergy K L t e (radialLift (side K) g)
  rw [old]
  norm_num [g, Fin.sum_univ_four]
  linarith [pow_pos hp 3]

end Navier.HangingFaceFlux.NineCell.Excess.Hierarchy
