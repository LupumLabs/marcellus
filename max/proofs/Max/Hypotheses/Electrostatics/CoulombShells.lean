import Max.Hypotheses.Electrostatics.AxialRegular
import Max.Hypotheses.Electrostatics.CoulombDerivative
import Max.Hypotheses.Electrostatics.SymmetryShells

/-! # The spatial derivative for the paired shells -/

namespace Max.Hypotheses.Electrostatics.Symmetry.Shells.Layout

set_option autoImplicit false
noncomputable section

open AxialRegular Set

variable (L : Layout)

def radii (i : Fin (L.n + 1)) : ℝ := L.r i
def strengths (i : Fin (L.n + 1)) : ℝ := 16 * L.d * L.r i ^ 2

private def contribution (x v : Space) (j : Fin 3) (p : Space) (q : ℝ) :=
  q / dist x p ^ 3 * v j - 3 * q / dist x p ^ 5 * Inner.inner ℝ (x - p) v * (x j - p j)

private theorem jacobian_component {ι : Type*} [Fintype ι] (p : ι → Space) (q : ι → ℝ)
    (x v : Space) (j : Fin 3) :
    jacobian p q x v j = ∑ i, contribution x v j (p i) (q i) := by
  rw [jacobian_apply]
  change (PiLp.projₗ (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 3 => ℝ) j) _ = _
  rw [map_sum]
  rfl

private theorem polar (z h q : ℝ) (v : Space) (j : Fin 3) :
    contribution (z • L.cloud.e) v j (h • L.cloud.e) q =
      ![1, 1, -2] j * (q / |z - h| ^ 3) * v j := by
  rw [contribution, L.cloud.dist_axis, ← sub_smul, real_inner_smul_left]
  have hsq : (z - h) ^ 2 = |z - h| ^ 2 := (sq_abs _).symm
  fin_cases j <;> simp [cloud, EuclideanSpace.inner_single_left]
  by_cases he : z = h
  · simp [he]
  have hp := (abs_pos.mpr (sub_ne_zero.mpr he)).ne'
  field_simp
  linear_combination -3 * q * v 2 * hsq

private theorem pair (z : ℝ) (i : Fin (L.n + 1)) (v : Space) (j : Fin 3) :
    (∑ b, contribution (z • L.cloud.e) v j (L.cloud.p (i, b)) (L.cloud.q (i, b))) =
      ![L.strengths i * (z ^ 2 - 2 * L.radii i ^ 2) / √(z ^ 2 + L.radii i ^ 2) ^ 5,
        L.strengths i / √(z ^ 2 + L.radii i ^ 2) ^ 3,
        L.strengths i * (L.radii i ^ 2 - 2 * z ^ 2) / √(z ^ 2 + L.radii i ^ 2) ^ 5] j *
          v j := by
  have hr := L.r_pos i
  have hs := Real.sq_sqrt (by positivity : 0 ≤ z ^ 2 + L.r i ^ 2)
  simp only [contribution, L.cloud.dist_equator, Fintype.sum_bool]
  fin_cases j <;>
    simp [cloud, EuclideanSpace.inner_single_left, inner_sub_left, inner_add_left,
      real_inner_smul_left, radii, strengths, abs_of_pos hr] <;>
    field_simp <;> (try rw [hs]) <;> ring

def diagonal (u z : ℝ) : Fin 3 → ℝ :=
  ![entry L.a (L.d * L.a ^ 2) (Jx L.radii L.strengths) 1 u z,
    entry L.a (L.d * L.a ^ 2) (Jy L.radii L.strengths) 1 u z,
    entry L.a (L.d * L.a ^ 2) (Jz L.radii L.strengths) (-2) u z]

theorem jacobian_diagonal (u : ℝ) {z : ℝ} (hz : z ∈ Ioo L.a 1) (v : Space) (j : Fin 3) :
    jacobian (L.cloud.sites L.height) (L.cloud.charges L.mass (L.weakened u)) (z • L.cloud.e)
      v j = L.diagonal u z j * v j := by
  have ha := L.a_pos
  have hp := ha.trans hz.1
  rw [jacobian_component]
  simp only [Fintype.sum_sum_type, Cloud.sites, Cloud.charges, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, L.pair, L.polar, Fintype.sum_bool]
  simp only [height, mass, weakened, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add,
    abs_of_pos (sub_pos.mpr hz.1), abs_of_neg (sub_neg.mpr hz.2), neg_sub,
    abs_of_pos (show 0 < z + L.a by positivity), abs_of_pos (show 0 < 1 + z by positivity),
    add_comm z 1]
  fin_cases j <;> simp [diagonal, entry, Jx, Jy, Jz, ← Finset.sum_mul, add_mul] <;> ring

theorem profileAt_eq_F (u : ℝ) {z : ℝ} (hz : z ∈ Ioo L.a 1) :
    L.profileAt u z = F L.a (L.d * L.a ^ 2) (B L.radii L.strengths) u z := by
  have hp := L.a_pos.trans hz.1
  have hm := sub_pos.mpr hz.2
  have h : L.cloud.background.B z * z = B L.radii L.strengths z := by
    rw [L.background]
    rfl
  rw [profileAt, h, inside, outer, F, show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]
  field_simp
  ring

theorem away_gap {z : ℝ} (hz : z ∈ Ioo L.a 1) :
    ∀ i, z • L.cloud.e ≠ L.cloud.sites L.height i := by
  rw [L.cloud.off_sites]
  have hp := L.a_pos
  intro i
  cases i <;> simp [height] <;> constructor <;> linarith [hz.1, hz.2]

theorem fderiv_diagonal (u : ℝ) {z : ℝ} (hz : z ∈ Ioo L.a 1) (v : Space) (j : Fin 3) :
    fderiv ℝ (field (L.cloud.sites L.height) (L.cloud.charges L.mass (L.weakened u)))
      (z • L.cloud.e) v j = L.diagonal u z j * v j := by
  rw [fderiv_field (L.away_gap hz), L.jacobian_diagonal u hz]

theorem hasDerivAt_profileAt (u : ℝ) {z : ℝ} (hz : z ∈ Ioo L.a 1) :
    HasDerivAt (L.profileAt u) (L.diagonal u z 2) z := by
  have h := hasDerivAt_axialField (q := L.cloud.charges L.mass (L.weakened u)) (L.away_gap hz)
  have hc (v : Space) : Inner.inner ℝ L.cloud.e v = v 2 := by
    simp [cloud, EuclideanSpace.inner_single_left]
  rw [hc, L.jacobian_diagonal u hz, show L.cloud.e 2 = 1 by simp [cloud], mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
  rw [axialField, L.field_profileAt u hw, real_inner_smul_right,
    real_inner_self_eq_norm_sq, L.cloud.unit, one_pow, mul_one]

theorem nondegenerate_iff {u z : ℝ} (hz : z ∈ Ioo L.a 1) (he : L.equilibriumAt u z) :
    Nondegenerate (L.cloud.sites L.height) (L.cloud.charges L.mass (L.weakened u))
      (z • L.cloud.e) ↔ ∀ j, L.diagonal u z j ≠ 0 :=
  (and_iff_right he).trans (bijective_iff_diagonal (L.fderiv_diagonal u hz))

theorem nondegenerate_of_regular {u z : ℝ}
    (hr : Regular L.a (L.d * L.a ^ 2) L.radii L.strengths u) (hz : z ∈ Ioo L.a 1)
    (he : L.equilibriumAt u z) :
    Nondegenerate (L.cloud.sites L.height) (L.cloud.charges L.mass (L.weakened u))
      (z • L.cloud.e) := by
  have hf := he.2
  rw [L.field_profileAt u hz, L.profileAt_eq_F u hz, smul_eq_zero] at hf
  have hn : L.cloud.e ≠ 0 := norm_pos_iff.mp (by rw [L.cloud.unit]; norm_num)
  obtain ⟨hx, hy, hz'⟩ := hr z hz (hf.resolve_right hn)
  rw [L.nondegenerate_iff hz he]
  intro j
  fin_cases j
  · exact hx
  · exact hy
  · exact hz'

end
end Max.Hypotheses.Electrostatics.Symmetry.Shells.Layout
