import Max.Hypotheses.Electrostatics.SpherePolynomial
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Dimension bound for restrictions to the two-sphere

Use the sphere relation to keep the last exponent at most one.
The two triangles of remaining exponents fit in a square.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section
open scoped Pointwise

section Reduction

variable {U : Type*} (X Y Z : U → ℝ)

private def mon (a b c : ℕ) := X ^ a * Y ^ b * Z ^ c

private def reduced (n : ℕ) : Submodule ℝ (U → ℝ) :=
  Submodule.span ℝ {g | ∃ a b c, a + b + c ≤ n ∧ c ≤ 1 ∧ mon X Y Z a b c = g}

private theorem mon_mem {a b c n : ℕ} (h : a + b + c ≤ n) (hc : c ≤ 1) :
    mon X Y Z a b c ∈ reduced X Y Z n :=
  Submodule.subset_span ⟨a, b, c, h, hc, rfl⟩

private theorem next_mon (sphere : Z ^ 2 = 1 - X ^ 2 - Y ^ 2)
    {a b c n : ℕ} (h : a + b + c ≤ n) (hc : c ≤ 1) :
    mon X Y Z a b (c + 1) ∈ reduced X Y Z (n + 1) := by
  rcases Nat.eq_zero_or_pos c with rfl | hp
  · exact mon_mem _ _ _ (by omega) le_rfl
  have : c = 1 := by omega
  subst c
  have he : mon X Y Z a b 2 =
      mon X Y Z a b 0 - mon X Y Z (a + 2) b 0 - mon X Y Z a (b + 2) 0 := by
    simp only [mon, sphere, pow_add, pow_zero]
    ring
  rw [show 1 + 1 = (2 : ℕ) by rfl, he]
  exact (reduced X Y Z (n + 1)).sub_mem
    ((reduced X Y Z (n + 1)).sub_mem (mon_mem _ _ _ (by omega) (by decide))
      (mon_mem _ _ _ (by omega) (by decide))) (mon_mem _ _ _ (by omega) (by decide))

private theorem affine_mul_mem (sphere : Z ^ 2 = 1 - X ^ 2 - Y ^ 2)
    (d u v w : ℝ) {n : ℕ} {g : U → ℝ} (hg : g ∈ reduced X Y Z n) :
    (d • (1 : U → ℝ) + u • X + v • Y + w • Z) * g ∈ reduced X Y Z (n + 1) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a, b, c, h, hc, rfl⟩ := hg
    let S := reduced X Y Z (n + 1)
    have hx : X * mon X Y Z a b c = mon X Y Z (a + 1) b c := by unfold mon; ring
    have hy : Y * mon X Y Z a b c = mon X Y Z a (b + 1) c := by unfold mon; ring
    have hz : Z * mon X Y Z a b c = mon X Y Z a b (c + 1) := by unfold mon; ring
    simp only [add_mul, smul_mul_assoc, one_mul, hx, hy, hz]
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem d (mon_mem _ _ _ (by omega) hc))
      (S.smul_mem u (mon_mem _ _ _ (by omega) hc)))
      (S.smul_mem v (mon_mem _ _ _ (by omega) hc)))
      (S.smul_mem w (next_mon _ _ _ sphere h hc))
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

private theorem reduced_le_span (n : ℕ) :
    ∃ g : Fin (n + 1) × Fin (n + 1) → U → ℝ,
      reduced X Y Z n ≤ Submodule.span ℝ (Set.range g) := by
  refine ⟨fun ij => if ij.1.val + ij.2.val ≤ n then mon X Y Z ij.1.val ij.2.val 0
    else mon X Y Z (n - ij.1.val) (n - ij.2.val) 1, Submodule.span_mono ?_⟩
  rintro _ ⟨a, b, c, h, hc, rfl⟩
  rcases Nat.eq_zero_or_pos c with rfl | hp
  · refine ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), ?_⟩
    exact if_pos (by change a + b ≤ n; omega)
  · refine ⟨(⟨n - a, by omega⟩, ⟨n - b, by omega⟩), ?_⟩
    dsimp only
    rw [if_neg (by omega), Nat.sub_sub_self (by omega : a ≤ n),
      Nat.sub_sub_self (by omega : b ≤ n), show c = 1 by omega]

end Reduction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- Values of ambient polynomials on the unit sphere. -/
def restrictions (n : ℕ) : Submodule ℝ ({x : V // ‖x‖ = 1} → ℝ) :=
  (space V n).map (LinearMap.funLeft ℝ ℝ Subtype.val)

private def coord (e : OrthonormalBasis (Fin 3) ℝ V) (i : Fin 3)
    (x : {x : V // ‖x‖ = 1}) : ℝ := e.repr x.val i

private theorem coord_sq (e : OrthonormalBasis (Fin 3) ℝ V) :
    coord e 2 ^ 2 = 1 - coord e 0 ^ 2 - coord e 1 ^ 2 := by
  ext x
  have h := EuclideanSpace.norm_sq_eq (e.repr x.val)
  rw [LinearIsometryEquiv.norm_map, x.property, one_pow, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.one_apply, coord]
  linarith

private theorem affine_eq (e : OrthonormalBasis (Fin 3) ℝ V)
    {f : V → ℝ} (hf : f ∈ affine V) :
    ∃ d u v w : ℝ, (fun x : {x : V // ‖x‖ = 1} => f x.val) =
      d • 1 + u • coord e 0 + v • coord e 1 + w • coord e 2 := by
  obtain ⟨d, l, hl⟩ := mem_affine.mp hf
  refine ⟨d, l (e 0), l (e 1), l (e 2), ?_⟩
  ext x
  have h := congrArg l (e.sum_repr x.val)
  simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul] at h
  simp only [hl, ← h, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, coord]
  ring

private theorem restrictions_le_reduced (e : OrthonormalBasis (Fin 3) ℝ V) (n : ℕ) :
    restrictions V n ≤ reduced (coord e 0) (coord e 1) (coord e 2) n := by
  rintro _ ⟨f, hf, rfl⟩
  refine Submodule.pow_induction_on_left' (affine V)
    (C := fun k g _ => (fun x : {x : V // ‖x‖ = 1} => g x.val) ∈
      reduced (coord e 0) (coord e 1) (coord e 2) k) ?_ ?_ ?_ hf
  · intro r
    have h := mon_mem (coord e 0) (coord e 1) (coord e 2)
      (a := 0) (b := 0) (c := 0) (n := 0) le_rfl (by decide)
    simp only [mon, pow_zero, mul_one] at h
    simpa [Algebra.algebraMap_eq_smul_one, Pi.smul_def] using Submodule.smul_mem _ r h
  · exact fun _ _ _ _ _ ha hb => Submodule.add_mem _ ha hb
  · intro g hg i y _ hy
    obtain ⟨d, u, v, w, he⟩ := affine_eq e hg
    have hm := affine_mul_mem _ _ _ (coord_sq e) d u v w hy
    rw [← he] at hm
    exact hm

/-- In three dimensions the spherical restriction space has dimension
at most the number of entries in an `(n + 1) × (n + 1)` square. -/
theorem restrictions_dimension [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V = 3) (n : ℕ) :
    FiniteDimensional ℝ (restrictions V n) ∧
      Module.finrank ℝ (restrictions V n) ≤ (n + 1) ^ 2 := by
  let e := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  obtain ⟨g, hg⟩ := reduced_le_span (coord e 0) (coord e 1) (coord e 2) n
  haveI := Module.Finite.span_of_finite ℝ (Set.finite_range g)
  have h := (restrictions_le_reduced e n).trans hg
  refine ⟨Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h),
    (Submodule.finrank_mono h).trans ?_⟩
  simpa only [Set.finrank, Fintype.card_prod, Fintype.card_fin, sq] using
    finrank_range_le_card (R := ℝ) g

end
end Max.Hypotheses.Electrostatics.SpherePolynomial
