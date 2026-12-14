import Max.Hypotheses.Electrostatics.KernelSphereEnergyOperator

/-! # Retained rows from a lower degree basis -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy

set_option autoImplicit false
noncomputable section

open MeasureTheory Module Finset

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {m n b : ℕ}

private theorem adapted (dim : finrank ℝ V = 3) (h : n ≤ m) :
    ∃ a : OrthonormalBasis (Fin ((m+1)^2)) ℝ (restrictions V m),
      ∀ i : Fin ((n+1)^2), a ⟨i.val, lt_of_lt_of_le i.isLt
        (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)⟩ = up h (basis dim n i) := by
  haveI := (restrictions_dimension dim m).1
  let s : Set (Fin ((m+1)^2)) := {i | i.val < (n+1)^2}
  let v : Fin ((m+1)^2) → restrictions V m :=
    fun i => if hi : i.val < (n+1)^2 then up h (basis dim n ⟨i.val, hi⟩) else 0
  let k : s → Fin ((n+1)^2) := fun i => ⟨i.val.val, i.property⟩
  have inj : Function.Injective k := fun _ _ e =>
    Subtype.ext (Fin.ext (congrArg (@Fin.val ((n+1)^2)) e))
  have orth : Orthonormal ℝ (s.restrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have ev (u : s) : s.restrict v u = up h (basis dim n (k u)) := dif_pos u.property
    rw [ev, ev, inner_up, orthonormal_iff_ite.mp (basis dim n).orthonormal]
    simp only [inj.eq_iff]
  obtain ⟨a, ha⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, restrictions_finrank dim]) orth
  refine ⟨a, fun i => ?_⟩
  rw [ha _ i.isLt]
  exact dif_pos i.isLt

private theorem retained (dim : finrank ℝ V = 3) (h : n+b ≤ m)
    (hb : b ≤ 2*m) (hn : n ≤ m) (f : restrictions V b)
    (a : OrthonormalBasis (Fin ((m+1)^2)) ℝ (restrictions V m)) :
    ((n : ℝ)+1)^2 * ‖up hb f‖^2 =
      ∑ i, ∑ j, inner ℝ (row (up hn (basis dim n i)) (a j)) (up hb f) ^ 2 := by
  let p := basis dim n
  let g i := up h (product (p i) f)
  have parseval (i) : inner ℝ (g i) (g i) =
      ∑ j, inner ℝ (row (up hn (p i)) (a j)) (up hb f) ^ 2 := by
    refine (a.sum_inner_mul_inner _ _).symm.trans (sum_congr rfl fun j _ => ?_)
    have eq : inner ℝ (g i) (a j) = inner ℝ (row (up hn (p i)) (a j)) (up hb f) := by
      change (⨍ x, (p i).val ⟨x.val, by simp⟩ * f.val ⟨x.val, by simp⟩ *
        (a j).val ⟨x.val, by simp⟩ ∂(volume : Measure V).toSphere) =
        ⨍ x, (p i).val ⟨x.val, by simp⟩ * (a j).val ⟨x.val, by simp⟩ *
          f.val ⟨x.val, by simp⟩ ∂(volume : Measure V).toSphere
      simp only [mul_right_comm]
    rw [real_inner_comm (g i), eq, sq (inner ℝ _ _)]
  have diag (x : UnitNode V) : ∑ i, (p i).val x * (p i).val x = ((n : ℝ)+1)^2 := by
    rw [← diagonal dim n x, kernel_eq dim x p]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, smul_eq_mul]
  have ht : m+m ≤ 2*m+2*m := by omega
  have eq : ((n : ℝ)+1)^2 • product (up hb f) (up hb f) =
      ∑ i, up ht (product (g i) (g i)) := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_sum, Finset.sum_apply]
    change ((n : ℝ)+1)^2 * (f.val x * f.val x) =
      ∑ i, (p i).val x * f.val x * ((p i).val x * f.val x)
    rw [← diag, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have e := congrArg (areaMoment V _) eq
  rw [map_smul, smul_eq_mul, map_sum] at e
  rw [← real_inner_self_eq_norm_sq, inner_area, e]
  exact sum_congr rfl fun i _ => parseval i

theorem op_rows (dim : finrank ℝ V = 3) (hb : b ≤ 2*m) (f : restrictions V b) :
    ∃ c : ℕ → ℕ → ℝ,
      ((m : ℝ) + 1)^2 * inner ℝ (up hb f) (op dim m (up hb f)) =
        ∑ i ∈ range ((m+1)^2), ∑ j ∈ range ((m+1)^2), c i j ^ 2 ∧
      (b ≤ m → (↑(m-b) + (1 : ℝ))^2 * ‖up hb f‖^2 =
        ∑ i ∈ range ((m-b+1)^2), ∑ j ∈ range ((m+1)^2), c i j ^ 2) := by
  have hn : m-b ≤ m := Nat.sub_le _ _
  obtain ⟨a, ha⟩ := adapted dim hn
  let e (i : ℕ) := if hi : i < (m+1)^2 then a ⟨i, hi⟩ else 0
  let c (i j : ℕ) := inner ℝ (row (e i) (e j)) (up hb f)
  have eq (i : Fin ((m+1)^2)) : e i.val = a i := dif_pos i.isLt
  have sums (N : ℕ) :
      ∑ i ∈ range N, ∑ j ∈ range ((m+1)^2), c i j ^ 2 =
        ∑ i : Fin N, ∑ j : Fin ((m+1)^2), c i.val j.val ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun _ _ => (Fin.sum_univ_eq_sum_range _ _).symm
  refine ⟨c, ?_, fun h => ?_⟩
  · rw [sums, op_matrix dim a]
    simp only [c, eq]
  · have eq' (i : Fin ((m-b+1)^2)) : e i.val = up hn (basis dim (m-b) i) :=
      (eq ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 2)⟩).trans
        (ha i)
    rw [sums, retained dim (by omega) hb hn f a]
    simp only [c, eq, eq']

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.SphereEnergy
