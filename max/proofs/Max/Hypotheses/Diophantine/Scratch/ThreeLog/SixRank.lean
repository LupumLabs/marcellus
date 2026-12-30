import Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixDegree

/-! # Linear growth modulo two coprime equations

In the trivariate polynomial ring, a family of degree at most n which is
independent modulo an ideal containing coprime nonzero f and g has size
at most d e (n + d + e + 2), for d and e their total degrees. Intersecting
the degree-bounded spaces of multiples accounts for the syzygy exactly.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRank

open MvPolynomial Module SixDegree

set_option autoImplicit false
noncomputable section

variable {f g : Poly} {I : Ideal Poly} {m n N : ℕ}

/-- Truncation of an ideal, viewed as a rational vector space. -/
def part (I : Ideal Poly) (n : ℕ) : Submodule ℚ (Low n) where
  carrier := {p | p.1 ∈ I}
  zero_mem' := I.zero_mem
  add_mem' := fun hx hy => I.add_mem hx hy
  smul_mem' r p h := by
    change r • p.1 ∈ I
    rw [smul_eq_C_mul]
    exact I.mul_mem_left _ h

def times (f : Poly) (h : f.totalDegree + m ≤ N) : Low m →ₗ[ℚ] Low N where
  toFun x := ⟨f * x.1, (mem_restrictTotalDegree ..).mpr ((totalDegree_mul _ _).trans
    ((Nat.add_le_add_left ((mem_restrictTotalDegree ..).mp x.2) _).trans h))⟩
  map_add' x y := Subtype.ext (mul_add f x.1 y.1)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

theorem rank (hf : f ≠ 0) (h : f.totalDegree + m ≤ N) :
    finrank ℚ (LinearMap.range (times f h)) = finrank ℚ (Low m) := by
  apply LinearMap.finrank_range_of_inj
  intro x y e
  exact Subtype.ext (mul_left_cancel₀ hf (congrArg Subtype.val e))

theorem within (hf : f ∈ I) (h : f.totalDegree + m ≤ N) :
    LinearMap.range (times f h) ≤ part I N := by
  rintro _ ⟨p, rfl⟩
  exact I.mul_mem_right p.1 hf

theorem common (hf : f ≠ 0) (cop : IsRelPrime f g)
    (df : f.totalDegree + (n + g.totalDegree) ≤ N)
    (dg : g.totalDegree + (n + f.totalDegree) ≤ N)
    (dh : (f * g).totalDegree + n ≤ N) :
    LinearMap.range (times f df) ⊓ LinearMap.range (times g dg) ≤
      LinearMap.range (times (f * g) dh) := by
  intro y hy
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := Submodule.mem_inf.mp hy
  have e : f * u.1 = g * v.1 := congrArg Subtype.val (hu.trans hv.symm)
  obtain ⟨w, hw⟩ := cop.dvd_of_dvd_mul_left (show f ∣ g * v.1 from ⟨_, e.symm⟩)
  have h : w.totalDegree ≤ n := by
    by_cases z : w = 0
    · simp [z]
    have dv := (mem_restrictTotalDegree ..).mp v.2
    rw [hw, totalDegree_mul_of_isDomain hf z] at dv
    omega
  refine ⟨⟨w, (mem_restrictTotalDegree ..).mpr h⟩, ?_⟩
  rw [← hv]
  apply Subtype.ext
  change f * g * w = g * v.1
  rw [hw]
  ring

theorem growth (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (hi : f ∈ I) (hj : g ∈ I) (n : ℕ) :
    let N := n + f.totalDegree + g.totalDegree
    finrank ℚ (Low N ⧸ part I N) ≤ f.totalDegree * g.totalDegree * (N + 2) := by
  intro N
  have df : f.totalDegree + (n + g.totalDegree) ≤ N := by dsimp [N]; omega
  have dg : g.totalDegree + (n + f.totalDegree) ≤ N := by dsimp [N]; omega
  have dh : (f * g).totalDegree + n ≤ N := by
    rw [totalDegree_mul_of_isDomain hf hg]
    dsimp [N]
    omega
  have k := Submodule.finrank_mono (sup_le (within hi df) (within hj dg))
  have l := Submodule.finrank_mono (common hf cop df dg dh)
  have u := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (times f df))
    (LinearMap.range (times g dg))
  rw [rank (mul_ne_zero hf hg)] at l
  rw [rank hf, rank hg] at u
  have r := Submodule.finrank_quotient_add_finrank (part I N)
  have e := mixed n f.totalDegree g.totalDegree
  dsimp [N] at *
  omega

/-- A convenient formulation using scalar polynomial relations. -/
theorem bound {ι : Type} [Fintype ι] (hf : f ≠ 0) (hg : g ≠ 0) (cop : IsRelPrime f g)
    (hi : f ∈ I) (hj : g ∈ I) (P : ι → Poly) (deg : ∀ i, (P i).totalDegree ≤ n)
    (free : ∀ c : ι → ℚ, (∑ i, C (c i) * P i) ∈ I → ∀ i, c i = 0) :
    Fintype.card ι ≤ f.totalDegree * g.totalDegree * (n + f.totalDegree + g.totalDegree + 2) := by
  let N := n + f.totalDegree + g.totalDegree
  let p (i : ι) : Low N :=
    ⟨P i, (mem_restrictTotalDegree ..).mpr ((deg i).trans (by dsimp [N]; omega))⟩
  have h : LinearIndependent ℚ (fun i => (part I N).mkQ (p i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have z : (part I N).mkQ (∑ i, c i • p i) = 0 := by simpa only [map_sum, map_smul] using hc
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at z
    apply free
    change ((∑ i, c i • p i : Low N) : Poly) ∈ I at z
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_C_mul, p] using z
  exact h.fintype_card_le_finrank.trans (growth hf hg cop hi hj n)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixRank
