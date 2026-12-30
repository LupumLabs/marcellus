import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryMatrix
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryCommon

/-! # Signed physical interpolation rows

Use the space of polynomial values on the actual test positions.
In particular every polynomial identity of the positions is already
removed before taking the determinant. The resulting Gram matrix
has order at most (r+1)(r+2)(r+3)/3 and is nonsingular for every
local sign choice, including those made after inspecting a fit.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryValues

open HeightApolloniusBinaryStrong HeightApolloniusBinaryCode HeightApolloniusJet
open HeightApolloniusBinaryMatrix HeightApolloniusBinaryGram
open HeightApolloniusRestriction HeightApolloniusHilbert HeightApolloniusDimension
open HeightApolloniusBinary (Bits support)
open Set Module

set_option autoImplicit false
noncomputable section

variable {n r b : ℕ} {p : Fin n → Space} {T : Set Space} {Y : Finset Space}
  {C : Code n} {w : Bits n} {P Q : Poly}

def points (Y : Finset Space) : Y → Point := fun y j => y.val j

abbrev Values (Y : Finset Space) (r : ℕ) := LinearMap.range (values (points Y) r)

abbrev Input (Y : Finset Space) (r : ℕ) := Values Y r × Values Y r

def obs (Y : Finset Space) (a : P.totalDegree ≤ r) : Values Y r :=
  ⟨fun y => read y P,⟨P,(MvPolynomial.mem_restrictTotalDegree ..).mpr a⟩,rfl⟩

theorem order (Y : Finset Space) (r : ℕ) :
    3 * finrank ℝ (Input Y r) ≤ (r+1)*(r+2)*(r+3) := by
  rw [← dimension r,finrank_prod]
  have bound : finrank ℝ (Values Y r) ≤ finrank ℝ (Low r) := LinearMap.finrank_range_le _
  omega

def pair (r : ℕ) (z : Y → ℝ) : Input Y r →ₗ[ℝ] Y → ℝ where
  toFun x i := x.1.val i - z i * x.2.val i
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

theorem realize (x : Values Y r) : ∃ P : Poly, P.totalDegree ≤ r ∧
    ∀ y : Y, x.val y = read y P := by
  obtain ⟨P,h⟩ := x.property
  exact ⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mp P.property,fun y => congrFun h.symm y⟩

def Square (p : Fin n → Space) (w : Bits n) (z : Y → ℝ) :=
  ∀ i, z i ^ 2 = product p (support w) i

theorem force (ok : Strong p T r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (sub : (Y : Set Space) ⊆ T) (many : b < Y.card) {z : Y → ℝ} (sq : Square p w z)
    (a : P.totalDegree ≤ r) (c : Q.totalDegree ≤ r)
    (zero : pair r z (obs Y a,obs Y c) = 0) :
    ∀ x ∈ T, read x P = 0 ∧ read x Q = 0 := by
  apply HeightApolloniusBinaryStrong.subset ok wc nz sub _ a c
  · intro y hy
    let i : Y := ⟨y,hy⟩
    have eq : read y P - z i * read y Q = 0 := congrFun zero i
    rw [sub_eq_zero.mp eq,mul_pow,sq i,mul_comm]
  simpa using many

theorem kernel (ok : Strong p T r b C) (wc : w ∈ C) (nz : w ≠ 0)
    (sub : (Y : Set Space) ⊆ T) (many : b < Y.card) {z : Y → ℝ} (sq : Square p w z) :
    ∀ x, pair r z x = 0 → x = 0 := by
  rintro ⟨u,v⟩ zero
  obtain ⟨P,a,left⟩ := realize u
  obtain ⟨Q,c,right⟩ := realize v
  have eq : pair r z (obs Y a,obs Y c) = 0 := by
    rw [show obs Y a = u from Subtype.ext (funext left).symm,
      show obs Y c = v from Subtype.ext (funext right).symm]
    exact zero
  have vanish := force ok wc nz sub many sq a c eq
  exact Prod.ext
    (Subtype.ext (funext fun i => (left i).trans (vanish i (sub i.property)).1))
    (Subtype.ext (funext fun i => (right i).trans (vanish i (sub i.property)).2))

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryValues
