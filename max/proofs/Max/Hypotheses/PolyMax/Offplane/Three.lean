import Max.Hypotheses.PolyMax.Offplane.Dependence
import Max.Hypotheses.PolyMax.Offplane.Lone.Exact
import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Plane

/-! # Three charges of mixed signs

At an equilibrium x of any charges, the sum W of the weights times x is
the sum of the weighted sites (`Offplane.centre`).

Three sites of space, not on one line, carry nonzero charges. At every
equilibrium W is not zero (`Offplane.three_mass`), since an affine
dependency of the three sites is zero. So every equilibrium is in each
plane through the sites (`Offplane.three_plane`,
`Offplane.three_outside`), and two charge vectors with a common
equilibrium are proportional (`Offplane.three_charge`).

With one negative charge, two positive charges and positive sum,
exactly one equilibrium has W ≤ 0 (`Offplane.three_light`), by
`Offplane.lone_exact`. With nonpositive sum there is none
(`Lone.light_empty`). With one nonzero charge and two positive charges,
every equilibrium with W ≤ 0 is nondegenerate
(`Offplane.three_regular`). With one positive charge, two negative charges
and negative sum, exactly one equilibrium has W ≥ 0
(`Offplane.three_heavy`), and with nonnegative sum there is none
(`Lone.heavy_empty`).

With two negative charges and one positive charge, at most one
equilibrium has W ≤ 0 and negative potential (`Offplane.three_low`), by
`Count.low_plane`. With two positive charges and one negative charge,
at most one equilibrium has W ≥ 0 and positive potential
(`Offplane.three_high`).

These statements leave one class uncounted for two positive charges and
one negative charge: the equilibria with W > 0 whose potential is not
positive.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

/-- At an equilibrium the sum of the weights times the point is the sum of the weighted
sites. -/
theorem centre {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    (hx : x ∈ equilibria q p) :
    (∑ j, weight p q x j) • x = ∑ j, weight p q x j • p j := by
  have eq := (mem_iff.mp hx).2
  rw [field_eq] at eq
  exact sub_eq_zero.mp eq

variable {p : Fin 3 → Space} {q : Fin 3 → ℝ} {x : Space} {k l : Fin 3}

private theorem range_three : Set.range p = {p 0, p 1, p 2} := by
  ext y
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> exact ⟨_,rfl⟩

private theorem three_vanish (line : ¬Collinear ℝ (Set.range p)) {w : Fin 3 → ℝ}
    (mass : ∑ j, w j = 0) (moment : ∑ j, w j • p j = 0) : w = 0 := by
  have line' : ¬Collinear ℝ {p 0, p 1, p 2} := by rwa [← range_three]
  exact vanish mass moment line' fun m m0 m1 m2 => by
    fin_cases m <;>
      first
      | exact absurd rfl m0
      | exact absurd rfl m1
      | exact absurd rfl m2

/-- Three sites lie in a plane ⟪v, x⟫ = b with v a unit vector. -/
theorem three_level (p : Fin 3 → Space) :
    ∃ v : Space, ‖v‖ = 1 ∧ ∃ b : ℝ, ∀ j, ⟪v, p j⟫ = b := by
  have plane : Coplanar ℝ (Set.range p) := by
    rw [range_three]
    exact coplanar_triple ℝ _ _ _
  obtain ⟨v,hv,b,level⟩ := Planar.normal plane
  exact ⟨v,hv,b,fun j => level _ (Set.mem_range_self j)⟩

/-- Three sites that are not on one line are at distinct points. -/
theorem three_injective (line : ¬Collinear ℝ (Set.range p)) : Function.Injective p := by
  have line' : ¬Collinear ℝ {p 0, p 1, p 2} := by rwa [← range_three]
  have h01 := ne₁₂_of_not_collinear line'
  have h02 := ne₁₃_of_not_collinear line'
  have h12 := ne₂₃_of_not_collinear line'
  intro i j
  fin_cases i <;> fin_cases j <;> intro e <;>
    first
    | rfl
    | exact absurd e h01
    | exact absurd e.symm h01
    | exact absurd e h02
    | exact absurd e.symm h02
    | exact absurd e h12
    | exact absurd e.symm h12

/-- At an equilibrium of three nonzero charges at sites that are not on one line, the sum
of the weights is not zero. -/
theorem three_mass (line : ¬Collinear ℝ (Set.range p)) (nz : ∀ j, q j ≠ 0)
    (hx : x ∈ equilibria q p) : ∑ j, weight p q x j ≠ 0 := by
  intro mass
  have moment := centre hx
  rw [mass,zero_smul] at moment
  have w0 := congrFun (three_vanish line mass moment.symm) 0
  rw [Pi.zero_apply,weight,div_eq_zero_iff] at w0
  rcases w0 with h | h
  · exact nz 0 h
  · exact (pow_pos (dist_pos.mpr ((mem_iff.mp hx).1 0)) 3).ne' h

/-- Every equilibrium of three nonzero charges at sites that are not on one line is in each
plane through the sites. -/
theorem three_plane {v : Space} {b : ℝ} (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (nz : ∀ j, q j ≠ 0) (hx : x ∈ equilibria q p) :
    ⟪v, x⟫ = b := by
  have h := congrArg (fun y => ⟪v, y⟫) (centre hx)
  simp only [inner_smul_right,inner_sum,level] at h
  rw [← sum_mul] at h
  exact mul_left_cancel₀ (three_mass line nz hx) h

/-- Every equilibrium of three nonzero charges at sites that are not on one line is coplanar
with the sites. -/
theorem three_outside (line : ¬Collinear ℝ (Set.range p)) (nz : ∀ j, q j ≠ 0) :
    outside p q = ∅ := by
  obtain ⟨v,hv,b,level⟩ := three_level p
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨eq,off⟩ := (outside_iff hv level line).mp hx
  exact off (three_plane level line nz eq)

/-- At three sites that are not on one line, a charge vector with an equilibrium at x is a
multiple of each vector of nonzero charges with an equilibrium at x. -/
theorem three_charge {q' : Fin 3 → ℝ} (line : ¬Collinear ℝ (Set.range p))
    (nz : ∀ j, q j ≠ 0) (hx : x ∈ equilibria q p) (hx' : x ∈ equilibria q' p) :
    ∃ c : ℝ, q' = c • q := by
  have ne := three_mass line nz hx
  have mass : ∑ j, ((∑ i, weight p q x i) * weight p q' x j -
      (∑ i, weight p q' x i) * weight p q x j) = 0 := by
    rw [sum_sub_distrib,← mul_sum,← mul_sum]
    ring
  have moment : ∑ j, ((∑ i, weight p q x i) * weight p q' x j -
      (∑ i, weight p q' x i) * weight p q x j) • p j = 0 := by
    simp only [sub_smul,mul_smul,sum_sub_distrib,← smul_sum]
    rw [← centre hx,← centre hx',smul_comm,sub_self]
  have zero := three_vanish line mass moment
  refine ⟨(∑ i, weight p q' x i) / ∑ i, weight p q x i,funext fun j => ?_⟩
  have dne := (pow_pos (dist_pos.mpr ((mem_iff.mp hx).1 j)) 3).ne'
  have e := congrFun zero j
  simp only [weight,Pi.zero_apply] at e ne ⊢
  have key := congrArg (· * dist x (p j) ^ 3) e
  simp only [sub_mul,mul_assoc,div_mul_cancel₀ _ dne,zero_mul] at key
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff ne]
  linarith

/-- Three charges at sites that are not on one line, one negative and two positive, of
positive sum: exactly one equilibrium has weights of nonpositive sum. -/
theorem three_light (line : ¬Collinear ℝ (Set.range p)) (neg : q k < 0)
    (pos : ∀ j, j ≠ k → 0 < q j) (total : 0 < ∑ j, q j) : ∃ x, Lone.light p q = {x} := by
  obtain ⟨v,hv,b,level⟩ := three_level p
  have nz (j : Fin 3) : q j ≠ 0 := by
    by_cases jk : j = k
    · rw [jk]
      exact neg.ne
    · exact (pos j jk).ne'
  rcases lone_exact hv level line neg pos total
    (fun j jk e => jk (three_injective line e)) with ⟨x,-,one,-⟩ | ⟨x,-,-,two⟩
  · exact ⟨x,one⟩
  · have mem : x ∈ outside p q := by
      rw [two]
      exact Set.mem_insert _ _
    rw [three_outside line nz] at mem
    exact absurd mem (Set.mem_empty_iff_false x).mp

/-- Three charges at sites that are not on one line, one nonzero and two positive: every
equilibrium whose weights have nonpositive sum is nondegenerate. -/
theorem three_regular (line : ¬Collinear ℝ (Set.range p)) (hk : q k ≠ 0)
    (pos : ∀ j, j ≠ k → 0 < q j) (hx : x ∈ Lone.light p q) :
    HasNondegenerateHessianAt (potential q p) x := by
  have nz (j : Fin 3) : q j ≠ 0 := by
    by_cases jk : j = k
    · rw [jk]
      exact hk
    · exact (pos j jk).ne'
  exact Lone.light_regular line pos hx
    (Or.inl (lt_of_le_of_ne hx.2 (three_mass line nz hx.1)))

/-- Three charges at sites that are not on one line, one positive and two negative, of
negative sum: exactly one equilibrium has weights of nonnegative sum. -/
theorem three_heavy (line : ¬Collinear ℝ (Set.range p)) (pos : 0 < q k)
    (neg : ∀ j, j ≠ k → q j < 0) (total : ∑ j, q j < 0) : ∃ x, Lone.heavy p q = {x} := by
  rw [← Lone.light_neg]
  refine three_light (q := -q) (k := k) line (by simpa using pos)
    (fun j jk => by simpa using neg j jk) ?_
  simp only [Pi.neg_apply,sum_neg_distrib]
  linarith

/-- Three charges at sites that are not on one line, two negative and one positive: at most
one equilibrium has weights of nonpositive sum and negative potential. -/
theorem three_low (line : ¬Collinear ℝ (Set.range p)) (kl : k ≠ l) (hk : q k < 0)
    (hl : q l < 0) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) :
    {x ∈ Lone.light p q | potential q p x < 0}.Subsingleton := by
  obtain ⟨v,hv,b,level⟩ := three_level p
  have nz (j : Fin 3) : q j ≠ 0 := by
    by_cases jk : j = k
    · rw [jk]
      exact hk.ne
    by_cases jl : j = l
    · rw [jl]
      exact hl.ne
    · exact (pos j jk jl).ne'
  have mem {y : Space} (hy : y ∈ {x ∈ Lone.light p q | potential q p x < 0}) :
      y ∈ {x ∈ Lone.light p q | ⟪v, x⟫ = b ∧ ∑ j, weight p q x j < 0 ∧
        potential q p x < 0} :=
    ⟨hy.1,three_plane level line nz hy.1.1,
      lt_of_le_of_ne hy.1.2 (three_mass line nz hy.1.1),hy.2⟩
  intro x hx x' hx'
  exact Twin.Count.low_plane hv level line (fun e => kl (three_injective line e)) hk hl pos
    (mem hx) (mem hx')

/-- Three charges at sites that are not on one line, two positive and one negative: at most
one equilibrium has weights of nonnegative sum and positive potential. -/
theorem three_high (line : ¬Collinear ℝ (Set.range p)) (kl : k ≠ l) (hk : 0 < q k)
    (hl : 0 < q l) (neg : ∀ j, j ≠ k → j ≠ l → q j < 0) :
    {x ∈ Lone.heavy p q | 0 < potential q p x}.Subsingleton := by
  have flip {y : Space} (hy : y ∈ {x ∈ Lone.heavy p q | 0 < potential q p x}) :
      y ∈ {x ∈ Lone.light p (-q) | potential (-q) p x < 0} := by
    refine ⟨by rw [Lone.light_neg]; exact hy.1,?_⟩
    rw [Lone.potential_neg,Pi.neg_apply]
    linarith [hy.2]
  intro x hx x' hx'
  exact three_low (q := -q) line kl (by simpa using hk) (by simpa using hl)
    (fun j jk jl => by simpa using neg j jk jl) (flip hx) (flip hx')

end
end Max.Hypotheses.PolyMax.Offplane
