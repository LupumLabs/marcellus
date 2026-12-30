import Max.Hypotheses.PolyMax.Projective.Level.Ends

/-! # Branches of the levels over the missing row

Sharing no root with the Cauchy transform is an open condition on the
coefficient chart where the polynomial is positive at the nodes. A branch over
a set of reals is a continuous family of polynomials of the levels without
shared root, parametrized by the missing row. Take a nonzero exponent. Through
every polynomial with the first 2a+1 rows and without shared root passes a
branch over a closed interval around its missing row. Two branches over a
preconnected set that agree at one point agree everywhere. At an interior
parameter a branch has a tangent velocity with unit drift of the missing row.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {q : Fin (2*a+2) → ℝ}
  {I J : Set ℝ} {γ γ₁ γ₂ : ℝ → Fin (2*a+2) → ℝ}

/-- The chart of monic polynomials of degree 2a+2 is injective. -/
theorem poly_injective (a : ℕ) : Function.Injective (poly a) := fun p q eq =>
  funext fun i => by rw [← coeff_poly p i,eq,coeff_poly]

private theorem poly_eval_complex (q : Fin (2*a+2) → ℝ) (u : ℂ) :
    ((poly a q).map Complex.ofRealHom).eval u =
      u ^ (2*a+2) + ∑ i : Fin (2*a+2), (q i : ℂ) * u ^ (i : ℕ) := by
  simp [poly,Polynomial.map_sum,eval_finsetSum]

private theorem root_bound {p : Fin (2*a+2) → ℝ} {M : ℝ} (bound : ∀ i, |p i| ≤ M) {u : ℂ}
    (root : ((poly a p).map Complex.ofRealHom).eval u = 0) : ‖u‖ ≤ (2*a+2) * M + 1 := by
  by_contra big
  rw [not_le] at big
  have M0 : 0 ≤ M := (abs_nonneg _).trans (bound ⟨0,by omega⟩)
  have nonneg : 0 ≤ (2*a+2) * M := by positivity
  have one : 1 ≤ ‖u‖ := by linarith
  rw [poly_eval_complex] at root
  have le : ‖u‖ ^ (2*a+2) ≤ (2*a+2) * M * ‖u‖ ^ (2*a+1) := by
    calc ‖u‖ ^ (2*a+2) = ‖∑ i : Fin (2*a+2), (p i : ℂ) * u ^ (i : ℕ)‖ := by
          rw [← norm_pow,eq_neg_of_add_eq_zero_left root,norm_neg]
      _ ≤ ∑ i : Fin (2*a+2), ‖(p i : ℂ) * u ^ (i : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin (2*a+2), M * ‖u‖ ^ (2*a+1) := sum_le_sum fun i _ => by
          rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
          exact mul_le_mul (bound i) (pow_le_pow_right₀ one (by omega)) (by positivity) M0
      _ = (2*a+2) * M * ‖u‖ ^ (2*a+1) := by
          simp
          ring
  have pos := pow_pos (zero_lt_one.trans_le one) (2*a+1)
  rw [pow_succ] at le
  nlinarith

private theorem cauchy_continuousAt (pos : ∀ j, 0 < (poly a q).eval (t j)) {u : ℂ}
    (off : ∀ j, (t j : ℂ) - u ≠ 0) :
    ContinuousAt (fun z : (Fin (2*a+2) → ℝ) × ℂ =>
      ∑ j, (↑(c j / (poly a z.1).eval (t j) ^ α) : ℂ) / ((t j : ℂ) - z.2)) (q,u) := by
  refine tendsto_finsetSum univ fun j _ => ?_
  have ev : ContinuousAt (fun z : (Fin (2*a+2) → ℝ) × ℂ => (poly a z.1).eval (t j)) (q,u) := by
    simp only [poly_eval]
    fun_prop
  have weight := (continuousAt_const (y := c j)).div (ev.rpow_const (Or.inl (pos j).ne'))
    (Real.rpow_pos_of_pos (pos j) α).ne'
  exact (Complex.continuous_ofReal.continuousAt.comp weight).div (by fun_prop) (off j)

/-- Sharing no root with the Cauchy transform persists near a point of the chart
whose polynomial is positive at the nodes. -/
theorem free_near (pos : ∀ j, 0 < (poly a q).eval (t j)) (free : Free t c α (poly a q)) :
    ∀ᶠ p in 𝓝 q, Free t c α (poly a p) := by
  let M := ‖q‖ + 1
  have size : ∀ᶠ p in 𝓝 q, ‖p‖ < M :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one ‖q‖)
  have cont : Continuous fun z : (Fin (2*a+2) → ℝ) × ℂ =>
      ((poly a z.1).map Complex.ofRealHom).eval z.2 := by
    simp only [poly_eval_complex]
    fun_prop
  have inner : ∀ᶠ p in 𝓝 q, ∀ u ∈ Metric.closedBall (0 : ℂ) ((2*a+2) * M + 1),
      ((poly a p).map Complex.ofRealHom).eval u = 0 →
        (∑ j, (↑(c j / (poly a p).eval (t j) ^ α) : ℂ) / ((t j : ℂ) - u)) ≠ 0 := by
    refine (isCompact_closedBall (0 : ℂ) _).eventually_forall_of_forall_eventually fun u _ => ?_
    by_cases root : ((poly a q).map Complex.ofRealHom).eval u = 0
    · have off (j) : (t j : ℂ) - u ≠ 0 := fun eq => by
        rw [← sub_eq_zero.mp eq] at root
        have bad := (eval_map_apply (p := poly a q) Complex.ofRealHom (t j)).symm.trans root
        exact (pos j).ne' (Complex.ofReal_eq_zero.mp bad)
      exact ((cauchy_continuousAt pos off).eventually_ne (free u root)).mono fun z ne _ => ne
    · exact (cont.continuousAt.eventually_ne root).mono fun z ne zero => absurd zero ne
  filter_upwards [size,inner] with p small all u root
  refine all u (mem_closedBall_zero_iff.mpr (root_bound (fun i => ?_) root)) root
  exact (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm p i).trans small.le)

/-- A continuous family over I of polynomials of the levels without shared root,
in the coefficient chart: the member at s has the first 2a+1 rows and missing row s. -/
def Branch (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) (I : Set ℝ) (γ : ℝ → Fin (2*a+2) → ℝ) : Prop :=
  ContinuousOn γ I ∧ ∀ s ∈ I, poly a (γ s) ∈ level t c α a s ∧ Free t c α (poly a (γ s))

/-- A branch restricts to every subset. -/
theorem Branch.mono (h : Branch t c α a I γ) (sub : J ⊆ I) : Branch t c α a J γ :=
  ⟨h.1.mono sub,fun s hs => h.2 s (sub hs)⟩

/-- Branches over two closed intervals with a common end, equal there, glue to a
branch over the interval between the outer ends. -/
theorem Branch.glue {x y z : ℝ} (h₁ : Branch t c α a (Set.Icc x y) γ₁)
    (h₂ : Branch t c α a (Set.Icc y z) γ₂) (eq : γ₁ y = γ₂ y) :
    Branch t c α a (Set.Icc x z) fun s => if s ≤ y then γ₁ s else γ₂ s := by
  have left : Set.EqOn (fun s => if s ≤ y then γ₁ s else γ₂ s) γ₁ (Set.Icc x y) :=
    fun s hs => if_pos hs.2
  have right : Set.EqOn (fun s => if s ≤ y then γ₁ s else γ₂ s) γ₂ (Set.Icc y z) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | lt
    · exact (if_pos le_rfl).trans eq
    · exact if_neg (not_le.mpr lt)
  have cover : Set.Icc x z ⊆ Set.Icc x y ∪ Set.Icc y z := fun s hs =>
    (le_total s y).imp (fun le => ⟨hs.1,le⟩) fun ge => ⟨ge,hs.2⟩
  refine ⟨((h₁.1.congr left).union_of_isClosed (h₂.1.congr right) isClosed_Icc
    isClosed_Icc).mono cover,fun s hs => ?_⟩
  rcases cover hs with mem | mem
  · rw [left mem]
    exact h₁.2 s mem
  · rw [right mem]
    exact h₂.2 s mem

/-- For a nonzero exponent, through a polynomial with the first 2a+1 rows and without
shared root passes a branch over a closed interval around its missing row. Nearby
polynomials with the first 2a+1 rows all lie on it, and its velocity at the
polynomial is a tangent direction with unit drift of the missing row. -/
theorem through (h : poly a q ∈ Phase.rows t c α (a+1) (2*a+1))
    (free : Free t c α (poly a q)) (hα : α ≠ 0) :
    ∃ γ : ℝ → Fin (2*a+2) → ℝ, ∃ δ > 0, γ (top t c α a (poly a q)) = q ∧
      Branch t c α a (Set.Icc (top t c α a (poly a q) - δ) (top t c α a (poly a q) + δ)) γ ∧
      (∀ᶠ p in 𝓝 q, poly a p ∈ Phase.rows t c α (a+1) (2*a+1) →
        p = γ (top t c α a (poly a p))) ∧
      ∃ v : Fin (2*a+2) → ℝ, HasDerivAt γ v (top t c α a (poly a q)) ∧
        Tangent t c α a (poly a q) (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)) ∧
        drift t c α (poly a q) (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)) (2*a+1) = 1 := by
  obtain ⟨γ,base,smooth,lvl,uniq,vel⟩ := arc h free hα
  have open_ : ∀ᶠ s in 𝓝 (top t c α a (poly a q)), Free t c α (poly a (γ s)) :=
    smooth.continuousAt.eventually (base.symm ▸ free_near (fun j => h.2.2.1 (t j)) free)
  have cont : ∀ᶠ s in 𝓝 (top t c α a (poly a q)), ContinuousAt γ s :=
    (smooth.eventually (by simp)).mono fun s hs => hs.continuousAt
  obtain ⟨ε,ε0,all⟩ := Metric.eventually_nhds_iff.mp (cont.and (lvl.and open_))
  have near {s : ℝ} (hs : s ∈ Set.Icc (top t c α a (poly a q) - ε/2)
      (top t c α a (poly a q) + ε/2)) : dist s (top t c α a (poly a q)) < ε := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  exact ⟨γ,ε/2,half_pos ε0,base,⟨fun s hs => (all (near hs)).1.continuousWithinAt,
    fun s hs => (all (near hs)).2⟩,uniq,vel⟩

/-- For a nonzero exponent, two branches over a preconnected set that agree at one of
its points agree on it. -/
theorem Branch.unique (h₁ : Branch t c α a I γ₁) (h₂ : Branch t c α a I γ₂) (hα : α ≠ 0)
    (conn : IsPreconnected I) {s₀ : ℝ} (mem : s₀ ∈ I) (eq : γ₁ s₀ = γ₂ s₀) :
    Set.EqOn γ₁ γ₂ I := by
  haveI := Subtype.preconnectedSpace conn
  let E : Set I := {s | γ₁ s = γ₂ s}
  have closed : IsClosed E := isClosed_eq h₁.1.restrict h₂.1.restrict
  have open_ : IsOpen E := isOpen_iff_mem_nhds.mpr fun s hs => by
    obtain ⟨γ,-,-,-,uniq,-⟩ := arc (h₁.2 s s.2).1.1 (h₁.2 s s.2).2 hα
    have follow {β : ℝ → Fin (2*a+2) → ℝ} (h : Branch t c α a I β) (base : β s = γ₁ s) :
        ∀ᶠ r in 𝓝[I] (s : ℝ), β r = γ r := by
      have tends : Tendsto β (𝓝[I] (s : ℝ)) (𝓝 (γ₁ s)) := base ▸ h.1 s s.2
      filter_upwards [tends.eventually uniq,self_mem_nhdsWithin] with r hr mem
      have eq := hr (h.2 r mem).1.1
      rwa [(h.2 r mem).1.2] at eq
    exact (eventually_nhds_subtype_iff I s fun r => γ₁ r = γ₂ r).mpr
      (((follow h₁ rfl).and (follow h₂ (Eq.symm hs))).mono fun r h => h.1.trans h.2.symm)
  have all := IsClopen.eq_univ ⟨closed,open_⟩ ⟨⟨s₀,mem⟩,eq⟩
  intro s hs
  exact (all ▸ Set.mem_univ (⟨s,hs⟩ : I) : (⟨s,hs⟩ : I) ∈ E)

/-- For a nonzero exponent, at a parameter in the interior of its domain a branch has
a velocity, which is a tangent direction with unit drift of the missing row. -/
theorem Branch.velocity (h : Branch t c α a I γ) (hα : α ≠ 0) {s : ℝ} (int : I ∈ 𝓝 s) :
    ∃ v : Fin (2*a+2) → ℝ, HasDerivAt γ v s ∧
      Tangent t c α a (poly a (γ s)) (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)) ∧
      drift t c α (poly a (γ s)) (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)) (2*a+1) = 1 := by
  obtain ⟨lvl,free⟩ := h.2 s (mem_of_mem_nhds int)
  obtain ⟨β,-,-,-,uniq,v,dβ,tan,one⟩ := arc lvl.1 free hα
  rw [lvl.2] at dβ
  refine ⟨v,dβ.congr_of_eventuallyEq ?_,tan,one⟩
  filter_upwards [(h.1.continuousAt int).eventually uniq,int] with r hr mem
  have eq := hr (h.2 r mem).1.1
  rwa [(h.2 r mem).1.2] at eq

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
