import Max.Hypotheses.PolyMax.Lone.Hidden.Flip
import Max.Hypotheses.PolyMax.Lone.Positive

/-! # Affinely independent sites

Sites lie in a real inner product space. At an equilibrium z, the sum
W of the weights times z is the sum of the weighted sites
(`Hidden.centre`).

Let the sites be affinely independent and some charge be nonzero. At
every equilibrium W is not zero (`Hidden.free_mass`), since the
weights would be an affine dependency of the sites. So every
equilibrium is in each hyperplane through the sites
(`Hidden.free_level`), and a charge vector with an equilibrium at z is
a multiple of each charge vector with an equilibrium at z
(`Hidden.free_charge`): the charges are fixed by the equilibrium up to
a factor.

Space embedded isometrically in a larger space keeps weights and
equilibria at embedded points (`Hidden.weight_map`,
`Hidden.equilibrium_map`) and affine independence of the sites
(`Hidden.free_map`).

Four charges at sites of space that are not coplanar, one negative and
three positive, of positive sum: exactly one equilibrium has weights of
nonpositive sum (`Hidden.four_light`). By `Hidden.light_exact` in
dimension four such equilibria are one point of space or a mirror pair
off it, and `Hidden.free_level` excludes the pair. With one positive and
three negative charges of negative sum, exactly one equilibrium has
weights of nonnegative sum (`Hidden.four_heavy`).
-/

namespace Max.Hypotheses.PolyMax.Lone.Hidden

open Electrostatics Finset Challenge Module
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} {a : Fin n → V} {q q' : Fin n → ℝ} {ν z : V} {b : ℝ} {i : Fin n}

/-- At an equilibrium the sum of the weights times the point is the sum of the weighted
sites. -/
theorem centre (hz : Equilibrium a q z) :
    (∑ j, weight a q z j) • z = ∑ j, weight a q z j • a j := by
  have h := hz.2
  rw [field_eq,sub_eq_zero] at h
  exact h

/-- At an equilibrium of affinely independent sites with some charge nonzero, the sum of the
weights is not zero. -/
theorem free_mass (free : AffineIndependent ℝ a) (nz : q i ≠ 0) (hz : Equilibrium a q z) :
    ∑ j, weight a q z j ≠ 0 := by
  intro mass
  have moment := centre hz
  rw [mass,zero_smul] at moment
  have zero := affineIndependent_iff.mp free univ (weight a q z) mass moment.symm i (mem_univ i)
  rw [weight,div_eq_zero_iff] at zero
  rcases zero with h | h
  · exact nz h
  · exact (pow_pos (dist_pos.mpr (hz.1 i)) 3).ne' h

/-- Every equilibrium of affinely independent sites with some charge nonzero is in each
hyperplane through the sites. -/
theorem free_level (free : AffineIndependent ℝ a) (nz : q i ≠ 0)
    (level : ∀ j, ⟪ν, a j⟫ = b) (hz : Equilibrium a q z) : ⟪ν, z⟫ = b := by
  have h := congrArg (fun y => ⟪ν, y⟫) (centre hz)
  simp only [inner_smul_right,inner_sum,level] at h
  rw [← sum_mul] at h
  exact mul_left_cancel₀ (free_mass free nz hz) h

/-- At affinely independent sites, a charge vector with an equilibrium at z is a multiple of
each charge vector, with some charge nonzero, that has an equilibrium at z. -/
theorem free_charge (free : AffineIndependent ℝ a) (nz : q i ≠ 0) (hz : Equilibrium a q z)
    (hz' : Equilibrium a q' z) : ∃ c : ℝ, q' = c • q := by
  have ne := free_mass free nz hz
  have mass : ∑ j, ((∑ l, weight a q z l) * weight a q' z j -
      (∑ l, weight a q' z l) * weight a q z j) = 0 := by
    rw [sum_sub_distrib,← mul_sum,← mul_sum]
    ring
  have moment : ∑ j, ((∑ l, weight a q z l) * weight a q' z j -
      (∑ l, weight a q' z l) * weight a q z j) • a j = 0 := by
    simp only [sub_smul,mul_smul,sum_sub_distrib,← smul_sum]
    rw [← centre hz,← centre hz',smul_comm,sub_self]
  have zero := affineIndependent_iff.mp free univ _ mass moment
  refine ⟨(∑ l, weight a q' z l) / ∑ l, weight a q z l,funext fun j => ?_⟩
  have dne := (pow_pos (dist_pos.mpr (hz.1 j)) 3).ne'
  have e := zero j (mem_univ j)
  simp only [weight] at e ne ⊢
  have key := congrArg (· * dist z (a j) ^ 3) e
  simp only [sub_mul,mul_assoc,div_mul_cancel₀ _ dne,zero_mul] at key
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff ne]
  linarith

variable {p : Fin n → Space} {x : Space}

/-- The weights of the embedded sites at an embedded point are the weights in space. -/
theorem weight_map (e : Space →ₗᵢ[ℝ] V) (x : Space) (j : Fin n) :
    weight (e ∘ p) q (e x) j = weight p q x j := by
  simp only [weight,Function.comp_apply,e.dist_map]

/-- An embedded point is an equilibrium of the embedded sites exactly when the point is an
equilibrium in space. -/
theorem equilibrium_map (e : Space →ₗᵢ[ℝ] V) :
    Equilibrium (e ∘ p) q (e x) ↔ Equilibrium p q x := by
  have fe : field (e ∘ p) q (e x) = e (field p q x) := by
    rw [field_eq,field_eq,map_sub,map_smul,map_sum]
    simp only [weight_map,map_smul,Function.comp_apply]
  constructor
  · intro h
    exact ⟨fun j eq => h.1 j (by rw [eq]; rfl),e.injective (by rw [← fe,h.2,map_zero])⟩
  · intro h
    exact ⟨fun j eq => h.1 j (e.injective eq),by rw [fe,h.2,map_zero]⟩

/-- Embedded affinely independent sites are affinely independent. -/
theorem free_map (e : Space →ₗᵢ[ℝ] V) (free : AffineIndependent ℝ p) :
    AffineIndependent ℝ (e ∘ p) := by
  rw [affineIndependent_iff] at free ⊢
  intro s w mass moment
  refine free s w mass (e.injective ?_)
  rw [map_sum,map_zero]
  simpa only [map_smul,Function.comp_apply] using moment

/-- Space embeds isometrically in a space of dimension four. -/
theorem exists_lift : ∃ _ : Space →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4), True := by
  have four : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1 := finrank_euclideanSpace_fin
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨four⟩
  obtain ⟨v,hv⟩ := finrank_pos_iff_exists_ne_zero.mp
    (by rw [four]; norm_num : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 4)))
  exact ⟨(Submodule.subtypeₗᵢ _).comp
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3 hv).repr.symm.toLinearIsometry,
    trivial⟩

/-- Four sites of space that are not coplanar are affinely independent. -/
theorem four_free {p : Fin 4 → Space} (space : ¬Coplanar ℝ (Set.range p)) :
    AffineIndependent ℝ p := by
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ p (n := 3) (by simp)]
  by_contra small
  exact space (coplanar_iff_finrank_le_two.mpr (by omega))

/-- Four charges at sites of space that are not coplanar, one negative and three positive,
of positive sum: exactly one equilibrium has weights of nonpositive sum. -/
theorem four_light {p : Fin 4 → Space} {q : Fin 4 → ℝ} {k : Fin 4}
    (space : ¬Coplanar ℝ (Set.range p)) (neg : q k < 0) (pos : ∀ j, j ≠ k → 0 < q j)
    (total : 0 < ∑ j, q j) : ∃ x, Lone.light p q = {x} := by
  have free := four_free space
  obtain ⟨e,-⟩ := exists_lift
  have four : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  obtain ⟨ν,unit,perp⟩ := exists_normal e (by omega)
  have apart (j : Fin 4) (jk : j ≠ k) : p j ≠ p k := fun eq => jk (free.injective eq)
  have inside {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ light e p q) : ⟪ν, z⟫ = 0 :=
    free_level (free_map e free) neg.ne (fun j => perp (p j)) hz.1
  rcases light_exact e four unit perp space pos neg total apart with ⟨x,one⟩ | ⟨z,off,two⟩
  · have mem : e x ∈ light e p q := by
      rw [one]
      exact Set.mem_singleton _
    refine ⟨x,Set.eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩⟩
    · refine ⟨mem_iff.mpr ((equilibrium_map e).mp mem.1),?_⟩
      have mass := mem.2
      simp only [weight_map] at mass
      exact mass
    · intro y hy
      exact light_subsingleton space pos hy
        ⟨mem_iff.mpr ((equilibrium_map e).mp mem.1),by
          have mass := mem.2
          simp only [weight_map] at mass
          exact mass⟩
  · have mem : z ∈ light e p q := by
      rw [two]
      exact Set.mem_insert _ _
    exact absurd (inside mem) off

/-- Four charges at sites of space that are not coplanar, one positive and three negative,
of negative sum: exactly one equilibrium has weights of nonnegative sum. -/
theorem four_heavy {p : Fin 4 → Space} {q : Fin 4 → ℝ} {k : Fin 4}
    (space : ¬Coplanar ℝ (Set.range p)) (pos : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (total : ∑ j, q j < 0) : ∃ x, Lone.heavy p q = {x} := by
  rw [← Lone.light_neg]
  refine four_light (q := -q) (k := k) space (by simpa using pos)
    (fun j jk => by simpa using neg j jk) ?_
  simp only [Pi.neg_apply,sum_neg_distrib]
  linarith

end
end Max.Hypotheses.PolyMax.Lone.Hidden
