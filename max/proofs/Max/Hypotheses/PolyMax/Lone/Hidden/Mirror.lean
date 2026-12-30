import Max.Hypotheses.PolyMax.Lone.Hidden.Count

/-! # One dimension up: at most two

Space is embedded isometrically and linearly in a real inner product
space of dimension four. `Hidden.light` is the set of equilibria of the
embedded sites whose weights have nonpositive sum. With every charge
but one positive and some site elsewhere than the site of that charge,
it is empty when the charges have nonpositive sum
(`Hidden.light_empty`, in any dimension).

With every charge but one positive, at sites that are not coplanar, any
two points of `Hidden.light` are at one distance from every point of the
embedded space (`Hidden.light_eq`). So they have equal norms and differ
by a vector orthogonal to the embedded space (`Hidden.perp`). In
dimension four these vectors are the multiples of one vector
(`Hidden.normal`), and at most one nonzero multiple keeps the norm.
Hence `Hidden.light` has at most two points (`Hidden.light_encard`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset Challenge Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z z' : V} {k : Fin n}

/-- The equilibria of the embedded sites whose weights have nonpositive sum. -/
def light (e : Space →ₗᵢ[ℝ] V) (p : Fin n → Space) (q : Fin n → ℝ) : Set V :=
  {z | Equilibrium (e ∘ p) q z ∧ ∑ j, weight (e ∘ p) q z j ≤ 0}

/-- With every charge but one positive, some site not at the site of that charge and the
charges of nonpositive sum, no equilibrium of the embedded sites has weights of nonpositive
sum. -/
theorem light_empty (e : Space →ₗᵢ[ℝ] V) (pos : ∀ j, j ≠ k → 0 < q j) {i : Fin n}
    (hi : p i ≠ p k) (total : ∑ j, q j ≤ 0) : light e p q = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hz => (mass_pos e pos hi total hz.1).not_ge hz.2

/-- Two points at one distance from every point of the embedded space have equal norms, and
their difference is orthogonal to the embedded space. -/
theorem perp (e : Space →ₗᵢ[ℝ] V) (same : ∀ x, dist z (e x) = dist z' (e x)) :
    ‖z‖ = ‖z'‖ ∧ ∀ x, ⟪z - z', e x⟫ = 0 := by
  have size : ‖z‖ = ‖z'‖ := by
    have h := same 0
    rwa [map_zero,dist_zero_right,dist_zero_right] at h
  refine ⟨size,fun x => ?_⟩
  have h := congrArg (· ^ 2) (same x)
  simp only [dist_eq_norm,norm_sub_sq_real] at h
  rw [size] at h
  rw [inner_sub_left]
  linarith

/-- In dimension four the vectors orthogonal to the embedded space are the multiples of one
vector. -/
theorem normal [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) (four : finrank ℝ V = 4) :
    ∃ g : V, ∀ v : V, (∀ x, ⟪v, e x⟫ = 0) → ∃ c : ℝ, v = c • g := by
  have three : finrank ℝ (LinearMap.range e.toLinearMap) = 3 := by
    rw [LinearMap.finrank_range_of_inj e.injective,finrank_euclideanSpace_fin]
  have one : finrank ℝ (LinearMap.range e.toLinearMap)ᗮ = 1 := by
    have h := (LinearMap.range e.toLinearMap).finrank_add_finrank_orthogonal
    omega
  obtain ⟨g,-,span⟩ := finrank_eq_one_iff'.mp one
  refine ⟨g,fun v hv => ?_⟩
  have mem : v ∈ (LinearMap.range e.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨x,rfl⟩
    exact hv x
  obtain ⟨c,hc⟩ := span ⟨v,mem⟩
  exact ⟨c,(congrArg Subtype.val hc).symm⟩

/-- With every charge but one positive, at sites that are not coplanar, embedded in a space
of dimension four, at most two equilibria of the embedded sites have weights of nonpositive
sum. -/
theorem light_encard [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) (four : finrank ℝ V = 4)
    (space : ¬Coplanar ℝ (Set.range p)) (pos : ∀ j, j ≠ k → 0 < q j) :
    (light e p q).encard ≤ 2 := by
  by_cases one : (light e p q).Subsingleton
  · exact (Set.encard_le_one_iff_subsingleton.mpr one).trans (by norm_num)
  obtain ⟨z,hz,z',hz',ne⟩ := Set.not_subsingleton_iff.mp one
  obtain ⟨g,hg⟩ := normal e four
  have nrm (c : ℝ) : ‖z - c • g‖ ^ 2 = ‖z‖ ^ 2 - 2 * (c * ⟪z, g⟫) + c ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real,norm_smul,real_inner_smul_right,mul_pow,Real.norm_eq_abs,sq_abs]
  have form {w : V} (hw : w ∈ light e p q) (wz : w ≠ z) :
      ∃ c : ℝ, c ≠ 0 ∧ w = z - c • g ∧ c * ‖g‖ ^ 2 - 2 * ⟪z, g⟫ = 0 := by
    obtain ⟨size,orth⟩ := perp e (light_eq e space pos hz.1 hz.2 hw.1 hw.2)
    obtain ⟨c,hc⟩ := hg (z - w) orth
    have eq : w = z - c • g := by
      rw [← hc]
      abel
    have c0 : c ≠ 0 := fun h => wz (by rw [eq,h,zero_smul,sub_zero])
    have quad : c * (c * ‖g‖ ^ 2 - 2 * ⟪z, g⟫) = 0 := by
      have h := nrm c
      rw [← eq,← size] at h
      linear_combination (-1 : ℝ) * h
    exact ⟨c,c0,eq,(mul_eq_zero.mp quad).resolve_left c0⟩
  obtain ⟨c',c0',eq',lin'⟩ := form hz' ne.symm
  have g0 : g ≠ 0 := fun h => ne (by rw [eq',h,smul_zero,sub_zero])
  have sub : light e p q ⊆ {z, z'} := fun w hw => by
    by_cases wz : w = z
    · exact Or.inl wz
    · obtain ⟨c,-,eq,lin⟩ := form hw wz
      have same : c = c' :=
        mul_right_cancel₀ (pow_pos (norm_pos_iff.mpr g0) 2).ne' (by linarith)
      exact Or.inr (show w = z' by rw [eq,eq',same])
  exact (Set.encard_le_encard sub).trans (Set.encard_pair ne).le

end

end Max.Hypotheses.PolyMax.Lone.Hidden
