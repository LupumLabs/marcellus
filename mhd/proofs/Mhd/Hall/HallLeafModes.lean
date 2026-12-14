import Mhd.Hall.HallLeafBasis

/-! Inverse coordinates and the magnetic-helicity Riesz operator on the exact native curl range. -/
namespace Mhd.HallLeafModes
open Mhd.HallAdjoint (Triple dot)
open Mhd.HallAdjoint.Periodic (Field pair)
open Mhd.NativeHallGuide
open Mhd.HallJacobi (Site grid)
noncomputable section

private def punit (i : Row) (r : Row) : ℤ := if r = i then 1 else 0
private def coeff (a : Row → ℤ) (i : I) : ℤ := ∑ r, a r * dualZ i r
private def combine {ι : Type*} [Fintype ι] (a : ι → Row → ℤ) (v : ι → ℤ) (r : Row) : ℤ :=
  ∑ i, v i * a i r

def packMap : Faces →ₗ[ℝ] (Row → ℝ) where
  toFun := pack
  map_add' a b := by funext r; rcases r with ⟨q,d⟩; fin_cases d <;> rfl
  map_smul' c a := by funext r; rcases r with ⟨q,d⟩; fin_cases d <;> rfl

def project : Faces →ₗ[ℝ] X :=
  (columns (fun r : Row ↦ fun i : I ↦ (dualZ i r : ℝ) / 54)).comp packMap

private theorem pack_realize (a : Row → ℤ) (r : Row) : pack (realize a) r = (a r : ℝ) := by
  rcases r with ⟨q,d⟩
  fin_cases d <;> rfl

private theorem unpack_single (r : Row) : unpack (single r) = realize (punit r) := by
  funext q
  simp [unpack, single, realize, punit, Pi.single_apply, eq_comm]

private theorem combine_realize {ι : Type*} [Fintype ι] (a : ι → Row → ℤ) (v : ι → ℤ) :
    columns (fun i ↦ realize (a i)) (fun i ↦ (v i : ℝ)) = realize (combine a v) := by
  funext q
  simp [columns, realize, unpack, combine, Finset.sum_apply, ← prod_mk_sum]

private theorem project_realize (a : Row → ℤ) :
    project (realize a) = (1 / 54 : ℝ) • (fun i ↦ (coeff a i : ℝ)) := by
  funext i
  simp [project, columns, packMap, pack_realize, coeff, Finset.sum_apply, div_eq_inv_mul,
    Finset.mul_sum, mul_left_comm]

private def scaled (a : Row → ℤ) (c : ℤ) : Row → ℤ := fun r ↦ c * a r
private theorem realize_scaled (a : Row → ℤ) (c : ℤ) :
    realize (scaled a c) = (c : ℝ) • realize a := by
  funext q
  simp [realize, unpack, scaled]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem coefficients_check (i j : I) :
    coeff (faceZ i) j = if i = j then 54 else 0 := by decide +revert +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem exact_check (r s : Row) :
    combine faceZ (coeff (curlZ (punit r))) s = scaled (curlZ (punit r)) 54 s := by
  decide +revert +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem adjoint_check (r s : Row) :
    currentZ (combine faceZ (fun i ↦ dualZ i r)) s = scaled (currentZ (punit r)) 54 s := by
  decide +revert +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem q_check (i : I) (r : Row) :
    currentZ (combine faceZ (fun j ↦ qZ j i)) r = scaled (pairingZ (faceZ i)) 3 r := by
  decide +revert +kernel

set_option maxRecDepth 12000 in
private theorem square_check (i j : I) :
    (∑ k, qZ k i * qZ j k) = if i = j then (if shell i then 48 else 6) else 0 := by
  decide +revert +kernel

theorem project_face (x : X) : project (face x) = x := by
  have eq : project.comp face = LinearMap.id := by
    apply coordinate_ext
    intro i
    ext j
    change project (face (single i)) j = single i j
    simp only [face, columns_single, project_realize, Pi.smul_apply, coefficients_check]
    by_cases h : i = j <;> simp [h, single, eq_comm]
  exact LinearMap.congr_fun eq x

theorem face_project_curl (a : Faces) : face (project (curl grid a)) = curl grid a := by
  have eq : face.comp (project.comp ((curl grid).comp unpack)) = (curl grid).comp unpack := by
    apply coordinate_ext
    intro r
    simp only [LinearMap.comp_apply, unpack_single, curl_realize, project_realize, map_smul]
    rw [show face (fun i ↦ (coeff (curlZ (punit r)) i : ℝ)) = _ from
      combine_realize faceZ (coeff (curlZ (punit r))), funext (exact_check r), realize_scaled,
      smul_smul]
    norm_num
  exact LinearMap.congr_fun eq (pack a)

theorem current_project (a : Faces) : current grid (face (project a)) = current grid a := by
  have eq : (current grid).comp (face.comp (project.comp unpack)) = (current grid).comp unpack := by
    apply coordinate_ext
    intro r
    have cp : project (unpack (single r)) =
        (1 / 54 : ℝ) • (fun i : I ↦ (dualZ i r : ℝ)) := by
      rw [unpack_single, project_realize]
      simp [coeff, punit]
    simp only [LinearMap.comp_apply, cp, map_smul, face, combine_realize, current_realize]
    rw [funext (adjoint_check r), realize_scaled, unpack_single, current_realize, smul_smul]
    norm_num
  exact LinearMap.congr_fun eq (pack a)

theorem current_Q (x : X) : current grid (face (Q x)) = pairing grid (face x) := by
  have eq : (current grid).comp (face.comp Q) = (pairing grid).comp face := by
    apply coordinate_ext
    intro i
    have qi : Q (single i) = (1/24 : ℝ) • (fun j : I ↦ (qZ j i : ℝ)) := by
      ext j
      simp [Q, div_eq_inv_mul]
    simp only [LinearMap.comp_apply, qi, map_smul, face, combine_realize, current_realize,
      columns_single]
    rw [funext (q_check i), realize_scaled, ← pairing_realize, smul_smul, smul_smul]
    norm_num
  exact LinearMap.congr_fun eq x

theorem Q_squared (i : I) : Q (Q (single i)) = rate i • single i := by
  rw [Q, columns_single]
  ext j
  change (∑ k, (qZ k i : ℝ) / 24 * ((qZ j k : ℝ) / 24)) = _
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div]
  simp_rw [← Int.cast_mul]
  rw [← Int.cast_sum, square_check]
  by_cases h : i = j
  · subst j
    cases hs : shell i <;> norm_num [hs, rate, single]
  · simp [h, Ne.symm h, single]

theorem face_range : LinearMap.range face = LinearMap.range (curl grid) := by
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨potential x, (face_eq_curl x).symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨project (curl grid p), face_project_curl p⟩

theorem mass_Q (x y : X) : mass y (Q x) = wedge grid (potential y) (face x) := by
  have swap (a b : Faces) : metricPair grid a b = metricPair grid b a := by
    simp [metricPair, pair, dot, mul_comm]
  rw [mass, swap, face_eq_curl y, curl_adjoint, current_Q, swap, wedge_eq_edgePair]

theorem helicity_Q (x : X) : helicity grid (potential x) = mass x (Q x) := by
  rw [helicity, mass_Q, face_eq_curl x]

theorem mass_Q_symmetric (x y : X) : mass y (Q x) = mass x (Q y) := by
  rw [mass_Q, mass_Q, face_eq_curl x, face_eq_curl y, wedge_curl_symmetric]

theorem face_injective : Function.Injective face := fun x y h ↦
  (project_face x).symm.trans ((congrArg project h).trans (project_face y))

end
end Mhd.HallLeafModes
