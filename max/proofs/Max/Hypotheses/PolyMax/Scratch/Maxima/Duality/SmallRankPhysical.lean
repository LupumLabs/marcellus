import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankTest
import Max.Hypotheses.PolyMax.Offplane.Split.Peak

/-! # A geometric form of the remaining two-positive question

The physical proposition uses arbitrary distinct marked labels in any
plane and the full library maximum predicate. Permutation and projection
give the four-site layout with marks 0 and 1. Conversely, a passing layout
in Cartesian coordinates produces two actual maxima in a plane through zero.
No universal exclusion is assumed in either direction.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankPhysical

open Electrostatics Challenge Offplane.Split Jet Actual SmallRankKernel SmallRankTest
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

/-- Opposite-side exclusion for exactly two positive sites, still open. -/
def TwoPositive : Prop :=
  ∀ {p : Fin 4 → Space} {q : Fin 4 → ℝ} {k l : Fin 4} {v e x y : Space} {b : ℝ},
    Function.Injective p → k ≠ l → q k < 0 → q l < 0 →
    (∀ j, j ≠ k → j ≠ l → 0 < q j) → ‖v‖ = 1 → (∀ j, ⟪v,p j⟫ = b) →
    ⟪v,e⟫ = 0 → ⟪e,p l - p k⟫ = 0 → 0 < ⟪e,x - p k⟫ → ⟪e,y - p k⟫ < 0 →
    Peak.Maximum p q v b x → Peak.Maximum p q v b y → False

/-- The same question with all charges eliminated. -/
def NoLayout : Prop :=
  ∀ {p : Fin 4 → V} {x y : V}, Layout p x y → ¬Test p x y

variable {p : Fin 4 → Space} {q : Fin 4 → ℝ} {k l : Fin 4} {v e x y : Space} {b : ℝ}

theorem order (ne : k ≠ l) : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 1 = l := by
  let f := Equiv.swap 0 k
  have h : 0 ≠ f l := by
    intro eq
    have h := congrArg f eq
    simp [f] at h
    exact ne h
  refine ⟨(Equiv.swap 1 (f l)).trans f,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide) h]
    exact Equiv.swap_apply_left _ _
  rw [Equiv.trans_apply,Equiv.swap_apply_left]
  exact Equiv.swap_apply_self _ _ _

theorem reindex (σ : Equiv.Perm (Fin 4)) (a : Fin 4 → V) (x : V) (q : Fin 4 → ℝ) :
    load (a ∘ σ) x (q ∘ σ) = load a x q :=
  Equiv.sum_comp σ (fun i => q i • atom (a i - x))

theorem fixed (B : Axes v) (unit : ‖v‖ = 1) (level : ∀ j, ⟪v,p j⟫ = b)
    (hx : ⟪v,x⟫ = b) (hy : ⟪v,y⟫ = b)
    (h : Layout (coord B ∘ p) (coord B x) (coord B y)) :
    Test (coord B ∘ p) (coord B x) (coord B y) ↔
      ∃ q, signs q ∧ Peak.Maximum p q v b x ∧ Peak.Maximum p q v b y := by
  rw [iff_exists h]
  have lift {z : Space} (on : ⟪v,z⟫ = b) (off : ∀ i, (coord B ∘ p) i ≠ coord B z)
      {q : Fin 4 → ℝ} (m : MaxJet (load (coord B ∘ p) (coord B z) q)) :
      Peak.Maximum p q v b z := by
    have ne (i) : z ≠ p i := fun eq => off i (congrArg (coord B) eq.symm)
    obtain ⟨eq,down⟩ := crest_of_max B level on ne m
    exact Peak.maximum unit level on eq down
  constructor
  · rintro ⟨q,s,m,n⟩
    exact ⟨q,s,lift hx h.offx m,lift hy h.offy n⟩
  rintro ⟨q,s,m,n⟩
  exact ⟨q,s,max_of_crest B level hx m.crit m.down,max_of_crest B level hy n.crit n.down⟩

theorem of_positions (h : NoLayout) : TwoPositive := by
  intro p q k l v e x y b inj ne left right pos unit level _ perp up dn m n
  obtain ⟨B⟩ := axes unit
  obtain ⟨σ,hk,hl⟩ := order ne
  let a := coord B ∘ p
  have hi : Function.Injective a := by
    intro i j eq
    by_contra bad
    exact coord_ne B (level i) (level j) (inj.ne bad) eq
  have geom : Layout (a ∘ σ) (coord B x) (coord B y) := by
    refine ⟨hi.comp σ.injective,?_,?_,?_⟩
    · rw [Function.comp_apply,Function.comp_apply,hk,hl]
      exact project_opposite B level m.plane n.plane perp up dn
    · exact fun i => coord_ne B (level _) m.plane ((mem_iff.mp m.crit).1 (σ i)).symm
    exact fun i => coord_ne B (level _) n.plane ((mem_iff.mp n.crit).1 (σ i)).symm
  have positive (i : Fin 4) (a : i ≠ 0) (b : i ≠ 1) : 0 < (q ∘ σ) i :=
    pos _ ((σ.injective.ne a).trans_eq hk) ((σ.injective.ne b).trans_eq hl)
  apply h geom
  apply (iff_exists geom).mpr
  refine ⟨q ∘ σ,⟨by simpa [hk],by simpa [hl],positive 2 (by decide) (by decide),
    positive 3 (by decide) (by decide)⟩,?_,?_⟩
  · rw [reindex]
    exact max_of_crest B level m.plane m.crit m.down
  rw [reindex]
  exact max_of_crest B level n.plane n.crit n.down

theorem of_physical (h : TwoPositive) : NoLayout := by
  intro p x y geo pass
  let v : Space := !₂[0,0,1]
  have unit : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    simp [v,Fin.sum_univ_three]
  obtain ⟨B⟩ := axes unit
  let P := vector B ∘ p
  have inj : Function.Injective P :=
    (Function.LeftInverse.injective (coord_vector B)).comp geo.inj
  have eq : coord B ∘ P = p := funext fun i => coord_vector B (p i)
  have lay : Layout (coord B ∘ P) (coord B (vector B x)) (coord B (vector B y)) := by
    rwa [eq,coord_vector,coord_vector]
  have test : Test (coord B ∘ P) (coord B (vector B x)) (coord B (vector B y)) := by
    rwa [eq,coord_vector,coord_vector]
  have level (i) : ⟪v,P i⟫ = 0 := flat B _
  obtain ⟨q,⟨a,b,c,d⟩,m,n⟩ := (fixed B unit level (flat B x) (flat B y) lay).mp test
  obtain ⟨e,zero,up,dn⟩ := geo.opp
  have project (z : V) : ⟪vector B e,vector B z - P 0⟫ = dot e (z-p 0) := by
    change ⟪vector B e,vector B z - vector B (p 0)⟫ = _
    rw [inner_sub_right,← coord_dot,← coord_dot,coord_vector]
    simp only [dot,Prod.fst_sub,Prod.snd_sub]
    ring
  refine h inj (by decide) a b ?_ unit level (flat B e) ((project (p 1)).trans zero)
    (up.trans_eq (project x).symm) ((project y).trans_lt dn) m n
  intro i i₀ i₁
  fin_cases i
  · exact (i₀ rfl).elim
  · exact (i₁ rfl).elim
  · exact c
  exact d

theorem physical_iff : TwoPositive ↔ NoLayout := ⟨of_physical,of_positions⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallRankPhysical
