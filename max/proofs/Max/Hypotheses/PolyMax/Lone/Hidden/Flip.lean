import Max.Hypotheses.PolyMax.Lone.Hidden.Summit

/-! # The mirror image in a hyperplane through the sites

Sites lie in a real inner product space, all in one hyperplane
⟪ν, w⟫ = b with ν a unit vector. `Hidden.flip` is the mirror image in
this hyperplane. It keeps the distances from the points of the
hyperplane (`Hidden.flip_dist`), hence the weights
(`Hidden.flip_weight`). At an equilibrium the sum of the weights times
the height over the hyperplane is zero (`Hidden.mass_height`), so the
mirror image of an equilibrium is an equilibrium
(`Hidden.flip_equilibrium`).

Embed space in a space of dimension four and let ν be a unit vector
orthogonal to the embedded space. A vector orthogonal to the embedded
space is a multiple of ν (`Hidden.line_of_perp`), and a vector
orthogonal to ν lies in the embedded space (`Hidden.range_of_perp`).
Let the sites not be coplanar, one charge be negative, every other
charge positive, the charges of positive sum and no other site at the
place of the negative charge. Then the equilibria of the embedded sites
whose weights have nonpositive sum are either one point of the embedded
space or one point off it and its mirror image (`Hidden.light_exact`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset Challenge Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {a : Fin n → V} {q : Fin n → ℝ} {ν z : V} {b : ℝ} {k : Fin n}

/-- The mirror image of z in the hyperplane ⟪ν, w⟫ = b, for a unit vector ν. -/
def flip (ν : V) (b : ℝ) (z : V) : V :=
  z - (2 * (⟪ν, z⟫ - b)) • ν

/-- For a unit vector ν, the mirror image of z is as far below the hyperplane as z is
above. -/
theorem flip_height (unit : ‖ν‖ = 1) (z : V) : ⟪ν, flip ν b z⟫ - b = -(⟪ν, z⟫ - b) := by
  rw [flip,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,unit]
  ring

/-- For a unit vector ν, a point and its mirror image are at one distance from every point
of the hyperplane. -/
theorem flip_dist (unit : ‖ν‖ = 1) {w : V} (hw : ⟪ν, w⟫ = b) (z : V) :
    dist (flip ν b z) w = dist z w := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_eq_norm,dist_eq_norm,flip,
    show z - (2 * (⟪ν, z⟫ - b)) • ν - w = (z - w) - (2 * (⟪ν, z⟫ - b)) • ν by abel,
    norm_sub_sq_real,real_inner_smul_right,norm_smul,unit,Real.norm_eq_abs,mul_one,sq_abs,
    inner_sub_left,real_inner_comm ν z,real_inner_comm ν w,hw]
  ring

/-- For a unit vector ν, a point off the hyperplane is not its mirror image. -/
theorem flip_ne (unit : ‖ν‖ = 1) (off : ⟪ν, z⟫ ≠ b) : z ≠ flip ν b z := fun e => off (by
  have h := flip_height (b := b) unit z
  rw [← e] at h
  linarith)

/-- For sites of the hyperplane ⟪ν, w⟫ = b, with ν a unit vector, the weights at a point
and at its mirror image are equal. -/
theorem flip_weight (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b) (z : V) (j : Fin n) :
    weight a q (flip ν b z) j = weight a q z j := by
  rw [weight,weight,flip_dist unit (level j)]

/-- At an equilibrium of sites of the hyperplane ⟪ν, w⟫ = b, the sum of the weights times
the height of the equilibrium over the hyperplane is zero. -/
theorem mass_height (level : ∀ j, ⟪ν, a j⟫ = b) (hz : Equilibrium a q z) :
    (∑ j, weight a q z j) * (⟪ν, z⟫ - b) = 0 := by
  have h := hz.2
  rw [field_eq] at h
  have e := congrArg (fun y => ⟪ν, y⟫) h
  simp only [inner_sub_right,real_inner_smul_right,inner_sum,inner_zero_right,level] at e
  rw [← sum_mul] at e
  linear_combination e

/-- For sites of the hyperplane ⟪ν, w⟫ = b, with ν a unit vector, the mirror image of an
equilibrium is an equilibrium. -/
theorem flip_equilibrium (unit : ‖ν‖ = 1) (level : ∀ j, ⟪ν, a j⟫ = b)
    (hz : Equilibrium a q z) : Equilibrium a q (flip ν b z) := by
  have zero := hz.2
  rw [field_eq] at zero
  refine ⟨fun j e => ?_,?_⟩
  · have h := flip_dist unit (level j) z
    rw [e,dist_self] at h
    exact hz.1 j (dist_eq_zero.mp h.symm)
  · rw [field_eq]
    simp only [flip_weight unit level]
    rw [flip,smul_sub,sub_right_comm,zero,zero_sub,smul_smul,neg_eq_zero]
    have h := mass_height level hz
    rw [show (∑ j, weight a q z j) * (2 * (⟪ν, z⟫ - b)) =
      2 * ((∑ j, weight a q z j) * (⟪ν, z⟫ - b)) by ring,h,mul_zero,zero_smul]

variable {p : Fin n → Space}

/-- Embed space in a space of dimension four and let ν be a unit vector orthogonal to the
embedded space. A vector orthogonal to the embedded space is its inner product with ν times
ν. -/
theorem line_of_perp [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) (four : finrank ℝ V = 4)
    (unit : ‖ν‖ = 1) (perp : ∀ x, ⟪ν, e x⟫ = 0) {v : V} (hv : ∀ x, ⟪v, e x⟫ = 0) :
    v = ⟪ν, v⟫ • ν := by
  obtain ⟨g,hg⟩ := normal e four
  obtain ⟨c,hc⟩ := hg ν perp
  obtain ⟨d,hd⟩ := hg v hv
  have one : c ^ 2 * ‖g‖ ^ 2 = 1 := by
    have h := congrArg (fun w => ‖w‖ ^ 2) hc
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,unit,one_pow] at h
    exact h.symm
  rw [hd,hc,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,smul_smul]
  have e : c * (d * ‖g‖ ^ 2) * c = d := by linear_combination d * one
  rw [e]

/-- Embed space in a space of dimension four and let ν be a unit vector orthogonal to the
embedded space. A vector orthogonal to ν lies in the embedded space. -/
theorem range_of_perp [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) (four : finrank ℝ V = 4)
    (unit : ‖ν‖ = 1) (perp : ∀ x, ⟪ν, e x⟫ = 0) (flat : ⟪ν, z⟫ = 0) : z ∈ Set.range e := by
  obtain ⟨y,⟨x,hx⟩,w,hw,sum⟩ :=
    (LinearMap.range e.toLinearMap).exists_add_mem_mem_orthogonal z
  have hx' : e x = y := hx
  have orth (x' : Space) : ⟪w, e x'⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hw (e x') ⟨x',rfl⟩
  have par := line_of_perp e four unit perp orth
  have zero : ⟪ν, w⟫ = 0 := by
    have h := flat
    rw [sum,inner_add_right,← hx',perp,zero_add] at h
    exact h
  rw [zero,zero_smul] at par
  exact ⟨x,by rw [sum,par,add_zero,hx']⟩

/-- Embed space in a space of dimension four and let ν be a unit vector orthogonal to the
embedded space. Let the sites not be coplanar, the charge of site k be negative, every other
charge positive, the charges of positive sum and no other site at the place of site k. Then
the equilibria of the embedded sites whose weights have nonpositive sum are either one point
of the embedded space, or one point off the embedded space and its mirror image. -/
theorem light_exact [FiniteDimensional ℝ V] (e : Space →ₗᵢ[ℝ] V) (four : finrank ℝ V = 4)
    (unit : ‖ν‖ = 1) (perp : ∀ x, ⟪ν, e x⟫ = 0) (space : ¬Coplanar ℝ (Set.range p))
    (pos : ∀ j, j ≠ k → 0 < q j) (neg : q k < 0) (total : 0 < ∑ j, q j)
    (apart : ∀ j, j ≠ k → p j ≠ p k) :
    (∃ x : Space, light e p q = {e x}) ∨
      ∃ z, ⟪ν, z⟫ ≠ 0 ∧ light e p q = {z, flip ν 0 z} := by
  obtain ⟨z,hz⟩ := light_nonempty e (by omega) pos neg total apart
  have level (j : Fin n) : ⟪ν, (e ∘ p) j⟫ = 0 := perp (p j)
  have two {y : V} (hy : y ∈ light e p q) : y = z ∨ y = flip ν 0 z := by
    have same := light_eq e space pos hy.1 hy.2 hz.1 hz.2
    obtain ⟨size,orth⟩ := Hidden.perp e same
    have par := line_of_perp e four unit perp orth
    obtain ⟨τ,hτ⟩ : ∃ τ : ℝ, τ = ⟪ν, y - z⟫ := ⟨_,rfl⟩
    rw [← hτ] at par
    have at_y : y = z + τ • ν := by rw [← par]; abel
    have sq : τ * (2 * ⟪ν, z⟫ + τ) = 0 := by
      have h : ‖y‖ ^ 2 = ‖z‖ ^ 2 := by rw [size]
      rw [at_y,norm_add_sq_real,real_inner_smul_right,norm_smul,unit,Real.norm_eq_abs,
        mul_one,sq_abs,real_inner_comm ν z] at h
      linear_combination h
    rcases mul_eq_zero.mp sq with none | full
    · exact Or.inl (by rw [at_y,none,zero_smul,add_zero])
    · refine Or.inr ?_
      rw [at_y,flip,sub_zero,show τ = -(2 * ⟪ν, z⟫) by linarith,neg_smul,sub_eq_add_neg]
  by_cases flat : ⟪ν, z⟫ = 0
  · obtain ⟨x,hx⟩ := range_of_perp e four unit perp flat
    refine Or.inl ⟨x,Set.eq_singleton_iff_unique_mem.mpr ⟨hx ▸ hz,fun y hy => ?_⟩⟩
    rw [hx]
    rcases two hy with same | mirror
    · exact same
    · rw [mirror,flip,flat,sub_zero,mul_zero,zero_smul,sub_zero]
  · refine Or.inr ⟨z,flat,Set.Subset.antisymm (fun y hy => two hy) ?_⟩
    rintro y (rfl | rfl)
    · exact hz
    · refine ⟨flip_equilibrium unit level hz.1,?_⟩
      simp only [flip_weight unit level]
      exact hz.2

end

end Max.Hypotheses.PolyMax.Lone.Hidden
