import Max.Hypotheses.PolyMax.Projective.Boundary
import Max.Hypotheses.PolyMax.Projective.Marked.Bound
import Max.Hypotheses.PolyMax.Projective.Level.Branch
import Max.Hypotheses.PolyMax.Projective.Level.Transfer
import Mathlib.Topology.MetricSpace.Sequences

/-! # The ends of the branches

Follow the branches that start at a polynomial with the first 2a+1 rows and
without shared root towards larger values of the missing row. The supremum of
their right ends is its reach. By `reach_mem` the reach is an ending: zero, or
the missing row of a monic polynomial without negative values that has a real
root, is positive at the nodes and has the first 2a+1 rows vanishing, or the
missing row of a polynomial with the first 2a+1 rows and a shared root.
Otherwise the right ends of the branches would converge along a sequence to a
polynomial without shared root, and the branch through the limit would continue
them.

By `ending_encard` there are finitely many endings. Polynomials with the same
reach, none on a branch starting at another, give distinct points of one level
just below it. So `apart_bound` bounds the number of polynomials none of which
lies on a branch starting at another.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

section Reach

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {Q Q' : ℝ[X]}

/-- The right ends of the branches over closed intervals that start at Q. -/
def ends (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) (Q : ℝ[X]) : Set ℝ :=
  {e | top t c α a Q ≤ e ∧ ∃ γ, Branch t c α a (Set.Icc (top t c α a Q) e) γ ∧
    poly a (γ (top t c α a Q)) = Q}

/-- The supremum of the right ends of the branches that start at Q. -/
def reach (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) (Q : ℝ[X]) : ℝ := sSup (ends t c α a Q)

/-- The missing row of Q is at most that of Q', and a branch over the closed interval
between them starts at Q and ends at Q'. -/
def Joined (t c : Fin n → ℝ) (α : ℝ) (a : ℕ) (Q Q' : ℝ[X]) : Prop :=
  top t c α a Q ≤ top t c α a Q' ∧
    ∃ γ, Branch t c α a (Set.Icc (top t c α a Q) (top t c α a Q')) γ ∧
      poly a (γ (top t c α a Q)) = Q ∧ poly a (γ (top t c α a Q')) = Q'

/-- For distinct nodes, nonzero coefficients and a positive exponent the right ends of
the branches that start at Q are bounded above. -/
theorem ends_bddAbove (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (hα : 0 < α)
    (a : ℕ) (Q : ℝ[X]) : BddAbove (ends t c α a Q) := by
  obtain ⟨M,le⟩ := top_bounded inj nz hα a
  refine ⟨M,fun e mem => ?_⟩
  obtain ⟨start,γ,br,-⟩ := mem
  have lvl := (br.2 e (Set.right_mem_Icc.mpr start)).1
  have bound := le _ lvl.1
  rw [lvl.2] at bound
  exact (le_abs_self e).trans bound

/-- For a nonzero exponent, from a polynomial with the first 2a+1 rows and without
shared root starts a branch whose right end is beyond its missing row. -/
theorem ends_extend (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q)
    (hα : α ≠ 0) : ∃ e ∈ ends t c α a Q, top t c α a Q < e := by
  have chart : poly a (fun i => Q.coeff i) = Q := poly_coeff h.1 h.2.1
  obtain ⟨γ,δ,δ0,base,br,-⟩ := through (chart.symm ▸ h) (chart.symm ▸ free) hα
  rw [chart] at base br
  exact ⟨top t c α a Q + δ,⟨by linarith,γ,br.mono (Set.Icc_subset_Icc_left (by linarith)),
    by rw [base,chart]⟩,by linarith⟩

/-- For distinct nodes, nonzero coefficients and a positive exponent the missing row
of a polynomial with the first 2a+1 rows and without shared root is less than its
reach. -/
theorem lt_reach (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (hα : 0 < α)
    (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q) :
    top t c α a Q < reach t c α a Q := by
  obtain ⟨e,mem,lt⟩ := ends_extend h free hα.ne'
  exact lt.trans_le (le_csSup (ends_bddAbove inj nz hα a Q) mem)

/-- For a nonzero exponent, from a polynomial with the first 2a+1 rows and without
shared root starts a branch that runs to any prescribed value below its reach. -/
theorem below_reach (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q)
    (hα : α ≠ 0) {s : ℝ} (lt : s < reach t c α a Q) :
    ∃ γ, Branch t c α a (Set.Icc (top t c α a Q) s) γ ∧ poly a (γ (top t c α a Q)) = Q := by
  obtain ⟨e₀,mem,-⟩ := ends_extend h free hα
  obtain ⟨e,⟨-,γ,br,base⟩,more⟩ := exists_lt_of_lt_csSup ⟨e₀,mem⟩ lt
  exact ⟨γ,br.mono (Set.Icc_subset_Icc_right more.le),base⟩

end Reach

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ} {Q : ℝ[X]}

/-- The endings: zero, the missing rows of the monic polynomials of degree 2a+2 without
negative values that have a real root, are positive at the nodes and have the first
2a+1 rows vanishing, and the missing rows of the polynomials with the first 2a+1 rows
that share a root with their Cauchy transform. -/
def ending (t c : Fin (n+1) → ℝ) (α : ℝ) (a : ℕ) : Set ℝ :=
  {0} ∪ (fun p : ℝ[X] × ℝ => top t c α a p.1) '' Boundary.points t c α (a+1) ∪
    top t c α a '' {Q ∈ Phase.rows t c α (a+1) (2*a+1) | ¬Free t c α Q}

private theorem eval_conj (R : ℝ[X]) (u : ℂ) :
    (R.map Complex.ofRealHom).eval (conj u) = conj ((R.map Complex.ofRealHom).eval u) := by
  rw [eval_map,eval_map,hom_eval₂]
  congr 1
  exact RingHom.ext fun r => (Complex.conj_ofReal r).symm

/-- For n+1 increasing nodes, nonzero coefficients and exponent at least one there are
at most 1 + (n+1) n^(a+1) + (a+1) C(w,a+1) endings, where w is half the number of
sign changes, rounded down. -/
theorem ending_encard (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (a : ℕ) :
    (ending t c α a).encard ≤
      ((1 + (n+1)*n^(a+1) + (a+1)*(budget c).choose (a+1) : ℕ) : ℕ∞) := by
  have shared : {Q ∈ Phase.rows t c α (a+1) (2*a+1) | ¬Free t c α Q} ⊆
      Prod.fst '' Marked.contacts t c α (a+1) := by
    rintro Q ⟨⟨monic,size,pos,rows⟩,bad⟩
    unfold Free at bad
    push Not at bad
    obtain ⟨u,root,zero⟩ := bad
    rcases lt_trichotomy u.im 0 with neg | real | up
    · refine ⟨(Q,conj u),⟨monic,size,pos,by simpa using neg,?_,?_,
        fun k hk => rows k (by omega)⟩,rfl⟩
      · rw [eval_conj,root,map_zero]
      · have eq := congrArg (starRingEnd ℂ) zero
        simpa [map_sum,map_div₀] using eq
    · have eq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using real)
      rw [eq] at root
      have bad := (eval_map_apply (p := Q) Complex.ofRealHom u.re).symm.trans root
      exact absurd (Complex.ofReal_eq_zero.mp bad) (pos u.re).ne'
    · exact ⟨(Q,u),⟨monic,size,pos,up,root,zero,fun k hk => rows k (by omega)⟩,rfl⟩
  have real := (Set.encard_image_le (fun p : ℝ[X] × ℝ => top t c α a p.1) _).trans
    (Boundary.bound ht nz ha (a+1))
  have common := (Set.encard_image_le (top t c α a) _).trans ((Set.encard_le_encard shared).trans
    ((Set.encard_image_le _ _).trans (Marked.bound ht nz ha (a+1))))
  refine (Set.encard_union_le _ _).trans ?_
  rw [Nat.cast_add]
  refine add_le_add ((Set.encard_union_le _ _).trans ?_) common
  rw [Nat.cast_add,Set.encard_singleton,Nat.cast_one]
  exact add_le_add le_rfl real

/-- For distinct nodes, nonzero coefficients and a positive exponent the reach of a
polynomial with the first 2a+1 rows and without shared root is an ending. -/
theorem reach_mem (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (hα : 0 < α)
    (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q) :
    reach t c α a Q ∈ ending t c α a := by
  set e := reach t c α a Q
  by_cases e0 : e = 0
  · exact Or.inl (Or.inl e0)
  have bdd := ends_bddAbove inj nz hα a Q
  obtain ⟨e₁,mem₁,-⟩ := ends_extend h free hα.ne'
  obtain ⟨R,small⟩ := top_small inj nz hα a (half_pos (abs_pos.mpr e0))
  obtain ⟨x,-,limit,hx⟩ := exists_seq_tendsto_sSup ⟨e₁,mem₁⟩ bdd
  have xt : Tendsto x atTop (𝓝 e) := limit
  choose γ br base using fun k => (hx k).2
  let p : ℕ → Fin (2*a+2) → ℝ := fun k => γ k (x k)
  have lvl (k) : poly a (p k) ∈ level t c α a (x k) :=
    ((br k).2 (x k) (Set.right_mem_Icc.mpr (hx k).1)).1
  have inside : ∃ᶠ k in atTop, p k ∈ Metric.closedBall (0 : Fin (2*a+2) → ℝ) R := by
    refine (xt.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr e0)))).frequently.mono
      fun k big => ?_
    rw [mem_closedBall_zero_iff,← size_poly]
    by_contra far
    have tiny := small _ (lvl k).1 (not_le.mp far).le
    rw [(lvl k).2] at tiny
    exact not_lt.mpr tiny big
  obtain ⟨q,-,φ,mono,tends⟩ :=
    tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall inside
  obtain ⟨nonneg,pos,rows,tops⟩ :=
    rows_limit inj nz hα (fun k => (lvl (φ k)).1) tends
  have xφ : Tendsto (fun k => x (φ k)) atTop (𝓝 e) := xt.comp mono.tendsto_atTop
  have last : top t c α a (poly a q) = e :=
    tendsto_nhds_unique tops (xφ.congr fun k => (lvl (φ k)).2.symm)
  by_cases real : ∃ y, (poly a q).eval y = 0
  · obtain ⟨y,hy⟩ := real
    exact Or.inl (Or.inr ⟨(poly a q,y),⟨poly_monic q,poly_natDegree q,nonneg,pos,hy,
      fun k hk => rows k (by omega)⟩,last⟩)
  have positive (y : ℝ) : 0 < (poly a q).eval y :=
    lt_of_le_of_ne (nonneg y) fun eq => real ⟨y,eq.symm⟩
  have mem : poly a q ∈ Phase.rows t c α (a+1) (2*a+1) :=
    ⟨poly_monic q,poly_natDegree q,positive,rows⟩
  by_cases shared : Free t c α (poly a q)
  swap
  · exact Or.inr ⟨poly a q,⟨mem,shared⟩,last⟩
  exfalso
  obtain ⟨β,δ,δ0,-,bβ,uniq,-⟩ := through mem shared hα.ne'
  rw [last] at bβ
  have close : ∀ᶠ k in atTop, e - δ < x (φ k) :=
    xφ.eventually (lt_mem_nhds (sub_lt_self e δ0))
  obtain ⟨k,eq,lt⟩ := ((tends.eventually uniq).and close).exists
  have meet : γ (φ k) (x (φ k)) = β (x (φ k)) := by
    have at_k : p (φ k) = β (top t c α a (poly a (p (φ k)))) := eq (lvl (φ k)).1
    rwa [(lvl (φ k)).2] at at_k
  have glued := (br (φ k)).glue (bβ.mono (Set.Icc_subset_Icc_left lt.le)) meet
  have le : x (φ k) ≤ e := le_csSup bdd (hx (φ k))
  have member : e + δ ∈ ends t c α a Q :=
    ⟨by linarith [(hx (φ k)).1],_,glued,by
      simp only [if_pos (hx (φ k)).1]
      exact base (φ k)⟩
  have most : e + δ ≤ e := le_csSup bdd member
  linarith

/-- For increasing nodes, nonzero coefficients and exponent at least one, finitely
many polynomials with the first 2a+1 rows, without shared root and with the same
reach, none on a branch starting at another, number at most C(v,a+1). Here v is
half the number of sign changes, rounded up. -/
theorem apart_card (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) {e : ℝ}
    (F : Finset ℝ[X]) (reg : ∀ Q ∈ F, Q ∈ Phase.rows t c α (a+1) (2*a+1) ∧ Free t c α Q)
    (same : ∀ Q ∈ F, reach t c α a Q = e)
    (apart : ∀ Q ∈ F, ∀ Q' ∈ F, Joined t c α a Q Q' → Q = Q') :
    F.card ≤ ((changes c + 1)/2).choose (a+1) := by
  classical
  have hα : 0 < α := zero_lt_one.trans_le ha
  rcases F.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨Q₀,m₀,most⟩ := F.exists_max_image (top t c α a) ne
  have below : top t c α a Q₀ < e :=
    same Q₀ m₀ ▸ lt_reach ht.injective nz hα (reg Q₀ m₀).1 (reg Q₀ m₀).2
  let s := (top t c α a Q₀ + e)/2
  have up (Q) (hQ : Q ∈ F) : top t c α a Q ≤ s :=
    (most Q hQ).trans (by change top t c α a Q₀ ≤ (top t c α a Q₀ + e)/2; linarith)
  have branch (Q) (hQ : Q ∈ F) : ∃ γ, Branch t c α a (Set.Icc (top t c α a Q) s) γ ∧
      poly a (γ (top t c α a Q)) = Q :=
    below_reach (reg Q hQ).1 (reg Q hQ).2 hα.ne' (by
      rw [same Q hQ]
      change (top t c α a Q₀ + e)/2 < e
      linarith)
  choose! γ br base using branch
  have key (Q) (hQ : Q ∈ F) (Q') (hQ' : Q' ∈ F) (le : top t c α a Q ≤ top t c α a Q')
      (eq : poly a (γ Q s) = poly a (γ Q' s)) : Q = Q' := by
    have agree := ((br Q hQ).mono (Set.Icc_subset_Icc_left le)).unique (br Q' hQ') hα.ne'
      isPreconnected_Icc (Set.right_mem_Icc.mpr (up Q' hQ')) (poly_injective a eq)
    refine apart Q hQ Q' hQ' ⟨le,γ Q,(br Q hQ).mono (Set.Icc_subset_Icc_right (up Q' hQ')),
      base Q hQ,?_⟩
    rw [agree (Set.left_mem_Icc.mpr (up Q' hQ'))]
    exact base Q' hQ'
  have inj : Set.InjOn (fun Q => poly a (γ Q s)) F := fun Q hQ Q' hQ' eq => by
    rcases le_total (top t c α a Q) (top t c α a Q') with le | le
    · exact key Q hQ Q' hQ' le eq
    · exact (key Q' hQ' Q hQ le eq.symm).symm
  have sub : (↑(F.image fun Q => poly a (γ Q s)) : Set ℝ[X]) ⊆ level t c α a s := by
    intro P hP
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp (mem_coe.mp hP)
    exact ((br Q hQ).2 s (Set.right_mem_Icc.mpr (up Q hQ))).1
  have le := (Set.encard_le_encard sub).trans (bound ht nz ha a s)
  rw [Set.encard_coe_eq_coe_finsetCard,card_image_of_injOn inj] at le
  exact_mod_cast le

/-- For n+1 increasing nodes, nonzero coefficients and exponent at least one, finitely
many polynomials with the first 2a+1 rows and without shared root, none on a branch
starting at another, number at most C(v,a+1) (1 + (n+1) n^(a+1) + (a+1) C(w,a+1)).
Here v and w are half the number of sign changes, rounded up and down. -/
theorem apart_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (ha : 1 ≤ α) (Z : Finset ℝ[X])
    (reg : ∀ Q ∈ Z, Q ∈ Phase.rows t c α (a+1) (2*a+1) ∧ Free t c α Q)
    (apart : ∀ Q ∈ Z, ∀ Q' ∈ Z, Joined t c α a Q Q' → Q = Q') :
    Z.card ≤ ((changes c + 1)/2).choose (a+1) *
      (1 + (n+1)*n^(a+1) + (a+1)*(budget c).choose (a+1)) := by
  classical
  have hα : 0 < α := zero_lt_one.trans_le ha
  have few : (Z.image (reach t c α a)).card ≤
      1 + (n+1)*n^(a+1) + (a+1)*(budget c).choose (a+1) := by
    have sub : (↑(Z.image (reach t c α a)) : Set ℝ) ⊆ ending t c α a := by
      intro e he
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp (mem_coe.mp he)
      exact reach_mem ht.injective nz hα (reg Q hQ).1 (reg Q hQ).2
    have le := (Set.encard_le_encard sub).trans (ending_encard ht nz ha a)
    rw [Set.encard_coe_eq_coe_finsetCard] at le
    exact_mod_cast le
  rw [card_eq_sum_card_image (reach t c α a) Z]
  refine (sum_le_card_nsmul _ _ _ fun e _ => apart_card ht nz ha (e := e) _
    (fun Q hQ => reg Q (mem_filter.mp hQ).1) (fun Q hQ => (mem_filter.mp hQ).2)
    fun Q hQ Q' hQ' => apart Q (mem_filter.mp hQ).1 Q' (mem_filter.mp hQ').1).trans ?_
  rw [smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ few

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
