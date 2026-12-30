import Max.Hypotheses.PolyMax.MarkedSite.Cone

/-! # A marked distance cannot vanish on the cone

An affine dependence requires at least three distinct sites. With a
vanishing second moment the minimum is four. On the finite chart the
second moment vanishes automatically for a relation supported on sites
at zero complex distance.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Module EuclideanGeometry Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {p : ι → Space} {j : ι}

theorem independent_pair (hp : Function.Injective p) (A : Finset ι)
    (small : A.card ≤ 2) : AffineIndependent ℝ (fun i : A => p i) := by
  by_cases h : A.card ≤ 1
  · haveI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by simpa using h)
    exact affineIndependent_of_subsingleton _ _
  by_contra dep
  have rank := (finrank_vectorSpan_le_iff_not_affineIndependent ℝ _
    (show Fintype.card A = 0+2 by rw [Fintype.card_coe]; omega)).mpr dep
  have sub := (vectorSpan_eq_bot_iff_subsingleton ℝ).mp
    (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero rank))
  obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge h)
  exact ne (hp (sub ⟨⟨a,ha⟩,rfl⟩ ⟨⟨b,hb⟩,rfl⟩))

variable [Fintype ι] {A : Finset ι} {u : ι → ℂ}

private theorem Balance.distance (bal : Balance p u) (x : Space) :
    ∑ i, u i * (dist x (p i) ^ 2 : ℝ) = ∑ i, u i * (‖p i‖^2 : ℝ) := by
  simp only [dist_eq_norm,norm_sub_sq_real,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_mul,mul_add,mul_sub,mul_left_comm (u _) (↑(2:ℝ)),Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,bal.1,bal.2,
    zero_mul,mul_zero,sub_zero,zero_add]

private theorem triangle {x y z a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (p : y * a + z * b = 0) (q : x * a + z * c = 0) (r : x * b + y * c = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : x = 0 := by
    apply (mul_eq_zero.mp (show 2 * a * b * x = 0 by
      linear_combination b * q + a * r - c * p)).resolve_left
    exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hb
  rw [hx,zero_mul,zero_add] at q r
  exact ⟨hx,(mul_eq_zero.mp r).resolve_right hc,(mul_eq_zero.mp q).resolve_right hc⟩

/-- Polarizing the second moment about each of three points gives an
invertible matrix of pairwise squared distances. -/
theorem Balance.four (bal : Balance p u) (hp : Function.Injective p) (nu : u ≠ 0)
    (sup : ∀ i, i ∉ A → u i = 0) (moment : ∑ i, u i * (‖p i‖^2 : ℝ) = 0) :
    4 ≤ A.card := by
  classical
  by_contra few
  have dep := bal.dependent nu sup
  have size : A.card = 3 := by
    by_contra ne
    exact dep (independent_pair hp A (by omega))
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp size
  let D (i j) : ℂ := (dist (p i) (p j) ^ 2 : ℝ)
  have nz {i j} (h : i ≠ j) : D i j ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (dist_ne_zero.mpr (hp.ne h)))
  have test (j) : u a * D j a + (u b * D j b + u c * D j c) = 0 := by
    have eq : ∑ i ∈ ({a,b,c} : Finset ι), u i * D j i = 0 :=
      (Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => by rw [sup i hi,zero_mul])).trans ((bal.distance (p j)).trans moment)
    simpa [ab,ac,bc] using eq
  obtain ⟨ha,hb,hc⟩ := triangle (x := u a) (y := u b) (z := u c) (nz ab) (nz ac) (nz bc)
    (by simpa [D] using test a) (by simpa [D,dist_comm (p b) (p a)] using test b)
    (by simpa [D,dist_comm (p c) (p a),dist_comm (p c) (p b)] using test c)
  apply nu
  funext i
  by_cases h : i ∈ ({a,b,c} : Finset ι)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> assumption
  exact sup i h

variable {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ Space)
  {c : ι → ℂ} {k l : ℕ} {r : Key κ → ℂ}

private theorem moment_of_finite (bal : Balance p u) (ha : r none ≠ 0)
    (zero : ∀ i, u i * gap e r (p i) = 0) :
    ∑ i, u i * (‖p i‖^2 : ℝ) = 0 := by
  apply (mul_eq_zero.mp (show r none * (∑ i, u i * (‖p i‖^2 : ℝ)) = 0 from ?_)).resolve_left ha
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => zero i)
  simp only [gap,mul_sub,mul_add,mul_left_comm (u _) (r none),mul_left_comm (u _) (2:ℂ),
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    bal.1,zero_mul,add_zero,Finset.sum_const_zero] at eq
  have inner : ∑ i, u i * (∑ s, r (some (some s)) * (⟪e s,p i⟫ : ℂ)) = 0 := by
    simp only [Finset.mul_sum,mul_left_comm (u _) (r _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,bal.2,mul_zero,Finset.sum_const_zero]
  simpa only [inner,mul_zero,sub_zero] using eq

omit [Fintype ι] in
private theorem select {d : ℕ} (mark : j ∈ A) (hd : 1 ≤ d) (large : d ≤ A.card) :
    ∃ B ⊆ A, j ∈ B ∧ B.card = d := by
  classical
  obtain ⟨B,inc,sub,size⟩ := Finset.exists_subsuperset_card_eq
    (Finset.singleton_subset_iff.mpr mark) (by simpa using hd : ({j} : Finset ι).card ≤ d) large
  exact ⟨B,sub,Finset.singleton_subset_iff.mp inc,size⟩

/-- On the cone only lines and circles through the marked site matter.
The extra moment equation raises the line threshold from three to four. -/
theorem avoids_cone {level : Prop} {d : ℕ} (hp : Function.Injective p) (active : c j ≠ 0)
    (hl : 0 < l) (hd : d = 3 ∨ d = 4 ∧ level)
    (line : ∀ A : Finset ι, j ∈ A → A.card = d → ¬ Collinear ℝ (p '' (A : Set ι)))
    (circle : ∀ A : Finset ι, j ∈ A → A.card = 4 → ¬ Concyclic (p '' (A : Set ι))) :
    Avoids e p c k l j True level := by
  classical
  intro r u nr nu sol cuts eq
  let A := Finset.univ.filter fun i => gap e r (p i) = 0
  have mem (i) : i ∈ A ↔ gap e r (p i) = 0 := by simp [A]
  have mark := (mem j).mpr eq
  have sup (i) (hi : i ∉ A) : u i = 0 := by
    by_contra ne
    exact hi ((mem i).mpr (sol.support e active hl eq i ne))
  have hn : Null r := cuts.1 trivial
  by_cases ha : r none = 0
  · have large : d ≤ A.card := by
      rcases hd with rfl|⟨rfl,hz⟩
      · by_contra small
        exact sol.1.dependent nu sup (independent_pair hp A (by omega))
      exact sol.1.four hp nu sup (cuts.2 hz)
    obtain ⟨B,sub,hj,size⟩ := select mark (by rcases hd with rfl|⟨rfl,_⟩ <;> decide) large
    apply line B hj size
    apply hn.collinear e nr ha
    rintro _ ⟨i,hi,rfl⟩
    exact (mem i).mp (sub hi)
  · have moment := moment_of_finite e sol.1 ha fun i =>
      mul_eq_zero.mpr (or_iff_not_imp_left.mpr (sol.support e active hl eq i))
    obtain ⟨B,sub,hj,size⟩ := select mark (by decide) (sol.1.four hp nu sup moment)
    apply circle B hj size
    apply hn.concyclic e ha
    rintro _ ⟨i,hi,rfl⟩
    exact (mem i).mp (sub hi)

end
end Max.Hypotheses.PolyMax.MarkedSite
