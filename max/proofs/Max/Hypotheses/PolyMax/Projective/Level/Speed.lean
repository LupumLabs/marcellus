import Max.Hypotheses.PolyMax.Projective.Level.Local

/-! # The speed of the top coefficient along the levels

Let Q have the first 2a+1 rows and let P be a tangent direction whose drift of
the missing row is one. At every complex root u of Q the value P(u) times the
Cauchy transform S(u) of the weights is -1/α. So Q shares no root with S. When
the roots of Q are distinct, interpolation at the roots gives the coefficient of
degree 2a+1 of P as -1/α times the sum of 1/(Q'(u) S(u)) over the roots. This
is the derivative of the top coefficient along every curve of levels
parametrized by the missing row. Without a shared root the sum vanishes exactly
when a nonzero direction of degree at most 2a fixes the first 2a+1 rows to
first order.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {Q P : ℝ[X]}

/-- The Cauchy transform of the weights c j / Q(t j)^α at a complex point u,
with kernel 1/(t j - u). -/
def cauchy (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) (u : ℂ) : ℂ :=
  ∑ j, (↑(c j / Q.eval (t j) ^ α) : ℂ) / ((t j : ℂ) - u)

/-- `Free` says that the Cauchy transform vanishes at no complex root of Q. -/
theorem free_iff : Free t c α Q ↔
    ∀ u : ℂ, (Q.map Complex.ofRealHom).eval u = 0 → cauchy t c α Q u ≠ 0 :=
  Iff.rfl

/-- The sum of 1/(Q'(u) S(u)) over the distinct complex roots u of Q, where S is
the Cauchy transform of the weights. -/
def residue (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) : ℂ :=
  ∑ u ∈ (Q.map Complex.ofRealHom).roots.toFinset,
    1 / ((Q.map Complex.ofRealHom).derivative.eval u * cauchy t c α Q u)

/-- A real polynomial commutes with complex conjugation. -/
theorem eval_conj (R : ℝ[X]) (u : ℂ) :
    (R.map Complex.ofRealHom).eval (conj u) = conj ((R.map Complex.ofRealHom).eval u) := by
  rw [eval_map,eval_map,hom_eval₂]
  congr 1
  exact RingHom.ext fun r => (Complex.conj_ofReal r).symm

/-- The Cauchy transform commutes with complex conjugation. -/
theorem cauchy_conj (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) (u : ℂ) :
    cauchy t c α Q (conj u) = conj (cauchy t c α Q u) := by
  simp [cauchy,map_sum,map_div₀]

/-- The sum of 1/(Q'(u) S(u)) over the complex roots of Q is a real number. -/
theorem residue_conj (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) :
    conj (residue t c α Q) = residue t c α Q := by
  rcases eq_or_ne Q 0 with rfl | ne
  · simp [residue]
  have ne' : Q.map Complex.ofRealHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr ne
  have closed (u : ℂ) (hu : u ∈ (Q.map Complex.ofRealHom).roots.toFinset) :
      conj u ∈ (Q.map Complex.ofRealHom).roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots ne',IsRoot.def] at hu ⊢
    rw [eval_conj,hu,map_zero]
  rw [residue,map_sum]
  refine sum_nbij' conj conj closed closed (fun u _ => Complex.conj_conj u)
    (fun u _ => Complex.conj_conj u) fun u _ => ?_
  rw [cauchy_conj,derivative_map,eval_conj,map_div₀,map_one,map_mul]

/-- A monic complex polynomial with distinct roots is the nodal polynomial of its roots. -/
theorem nodal_roots {S : ℂ[X]} (monic : S.Monic) (nodup : S.roots.Nodup) :
    Lagrange.nodal S.roots.toFinset id = S := by
  rw [Lagrange.nodal_eq,prod_eq_multiset_prod,Multiset.toFinset_val,nodup.dedup]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq monic IsAlgClosed.card_roots_eq_natDegree

/-- At a point of the first 2a+1 rows and a complex point u off the nodes, a tangent
direction P with unit drift of the missing row satisfies
α P(u) S(u) - α Q(u) ∑ c j P(t j) / Q(t j)^(α+1) / (t j - u) = -1, where S is the Cauchy
transform of the weights. Here -α times the sum is the first-order change of S(u) when Q
moves in the direction P. -/
theorem tangent_cauchy (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    (one : drift t c α Q P (2*a+1) = 1) {u : ℂ} (off : ∀ j, (t j : ℂ) ≠ u) :
    (α : ℂ) * (P.map Complex.ofRealHom).eval u * cauchy t c α Q u -
      (α : ℂ) * (Q.map Complex.ofRealHom).eval u *
        ∑ j, (↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) / ((t j : ℂ) - u) = -1 := by
  obtain ⟨monic,size,pos,rows⟩ := h
  obtain ⟨deg,flat⟩ := tan
  let S := Q.map Complex.ofRealHom
  let T := P.map Complex.ofRealHom
  let A := T /ₘ (X - C u)
  let B := S /ₘ (X - C u)
  have dS : S.natDegree = 2*(a+1) := (natDegree_map _).trans size
  have dA : A.natDegree < 2*a+1 := by
    change (T /ₘ (X - C u)).natDegree < _
    rw [natDegree_divByMonic _ (monic_X_sub_C u),natDegree_X_sub_C,natDegree_map]
    omega
  have dB : B.natDegree = 2*a+1 := by
    change (S /ₘ (X - C u)).natDegree = _
    rw [natDegree_divByMonic _ (monic_X_sub_C u),natDegree_X_sub_C,dS]
    rfl
  have lead : B.coeff (2*a+1) = 1 := by
    rw [← dB,coeff_natDegree]
    refine (leadingCoeff_divByMonic_of_monic (monic_X_sub_C u) ?_).trans
      (monic.map _).leadingCoeff
    rw [degree_X_sub_C,degree_eq_natDegree (monic.map _).ne_zero,dS]
    exact_mod_cast (by omega : 1 ≤ 2*(a+1))
  have power (i : ℕ) : (α : ℂ) *
      ∑ j, (↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) * (t j : ℂ) ^ i =
      -(↑(drift t c α Q P i) : ℂ) := by
    rw [drift]
    push_cast
    rw [neg_mul,neg_neg]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  have high : (α : ℂ) *
      ∑ j, (↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) * B.eval (t j : ℂ) = -1 := by
    rw [sum_eval (fun j => (t j : ℂ)) _ B (show B.natDegree < 2*a+2 by omega),mul_sum,
      sum_range_succ,lead,one_mul,power,one,
      sum_eq_zero fun i hi => by
        rw [mul_left_comm,power,flat i (mem_range.mp hi),Complex.ofReal_zero,neg_zero,mul_zero],
      zero_add,Complex.ofReal_one]
  have low := rows_test rows dA
  have term (j) : (↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) * B.eval (t j : ℂ) =
      T.eval u * ((↑(c j / Q.eval (t j) ^ α) : ℂ) / ((t j : ℂ) - u)) +
        (↑(c j / (Q.eval (t j))^α) : ℂ) * A.eval (t j : ℂ) -
        S.eval u * ((↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) / ((t j : ℂ) - u)) := by
    have pj := (pos (t j)).ne'
    have qj := Complex.ofReal_ne_zero.mpr pj
    have rj := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (pos (t j)) α).ne'
    have eS : S.eval (t j : ℂ) = (↑(Q.eval (t j)) : ℂ) := eval_map_apply Complex.ofRealHom (t j)
    have eT : T.eval (t j : ℂ) = (↑(P.eval (t j)) : ℂ) := eval_map_apply Complex.ofRealHom (t j)
    have gap : (t j : ℂ) - u ≠ 0 := sub_ne_zero.mpr (off j)
    have eQ := eval_split S u (t j : ℂ)
    have eP := eval_split T u (t j : ℂ)
    rw [eS] at eQ
    rw [eT] at eP
    have eB : B.eval (t j : ℂ) = ((↑(Q.eval (t j)) : ℂ) - S.eval u) / ((t j : ℂ) - u) := by
      rw [eq_div_iff gap,eQ]
      ring
    rw [eB,Real.rpow_add_one pj]
    push_cast
    rw [eP]
    field_simp
    ring
  have split : ∑ j, (↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) * B.eval (t j : ℂ) =
      T.eval u * cauchy t c α Q u -
        S.eval u * ∑ j, (↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) / ((t j : ℂ) - u) := by
    rw [cauchy,mul_sum,mul_sum,← add_zero (∑ j, T.eval u * _),← low,← sum_add_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => term j
  have goal : (α : ℂ) * T.eval u * cauchy t c α Q u - (α : ℂ) * S.eval u *
      ∑ j, (↑(c j * P.eval (t j) / (Q.eval (t j))^(α+1)) : ℂ) / ((t j : ℂ) - u) = -1 := by
    linear_combination high - (α : ℂ) * split
  exact goal

/-- At a point of the first 2a+1 rows, a tangent direction P with unit drift of the
missing row satisfies α P(u) S(u) = -1 at every complex root u of Q, where S is the
Cauchy transform of the weights. -/
theorem tangent_root (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    (one : drift t c α Q P (2*a+1) = 1) {u : ℂ}
    (root : (Q.map Complex.ofRealHom).eval u = 0) :
    (α : ℂ) * (P.map Complex.ofRealHom).eval u * cauchy t c α Q u = -1 := by
  have off (j : Fin n) : (t j : ℂ) ≠ u := by
    rintro rfl
    have bad := (eval_map_apply (p := Q) Complex.ofRealHom (t j)).symm.trans root
    exact (h.2.2.1 (t j)).ne' (Complex.ofReal_eq_zero.mp bad)
  have key := tangent_cauchy h tan one off
  rwa [root,mul_zero,zero_mul,sub_zero] at key

/-- A point of the first 2a+1 rows with a tangent direction of unit drift of the missing
row shares no root with the Cauchy transform of its weights. -/
theorem free_of_tangent (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    (one : drift t c α Q P (2*a+1) = 1) : Free t c α Q := by
  intro u root zero
  have key := tangent_root h tan one root
  rw [show cauchy t c α Q u = 0 from zero,mul_zero] at key
  exact one_ne_zero (neg_eq_zero.mp key.symm)

/-- At a point of the first 2a+1 rows whose complex roots are distinct, the coefficient
of degree 2a+1 of a tangent direction with unit drift of the missing row is -1/α times
the sum of 1/(Q'(u) S(u)) over the complex roots u of Q. -/
theorem tangent_top (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    (one : drift t c α Q P (2*a+1) = 1) (sep : Q.Separable) :
    (↑(P.coeff (2*a+1)) : ℂ) = -(1/(α : ℂ)) * residue t c α Q := by
  have hα : (α : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    rintro rfl
    simp [drift] at one
  let S := Q.map Complex.ofRealHom
  let T := P.map Complex.ofRealHom
  have nodup : S.roots.Nodup := nodup_roots sep.map
  have mS : S.Monic := h.1.map _
  have dS : S.natDegree = 2*a+2 := (natDegree_map _).trans h.2.1
  have card : S.roots.toFinset.card = 2*a+2 := by
    rw [Multiset.toFinset_card_of_nodup nodup,IsAlgClosed.card_roots_eq_natDegree,dS]
  have nodal := nodal_roots mS nodup
  have small : T.degree < S.roots.toFinset.card := by
    rw [card]
    exact lt_of_le_of_lt degree_le_natDegree
      (by exact_mod_cast (natDegree_map_le.trans_lt tan.1))
  have top := Lagrange.coeff_eq_sum (v := id) (Set.injOn_id _) small
  rw [card,show 2*a+2-1 = 2*a+1 by omega,coeff_map] at top
  rw [residue,mul_sum]
  refine top.trans (sum_congr rfl fun u hu => ?_)
  have root : S.eval u = 0 := (mem_roots mS.ne_zero).mp (Multiset.mem_toFinset.mp hu)
  have key := tangent_root h tan one root
  have slope : ∏ w ∈ S.roots.toFinset.erase u, (id u - id w) = S.derivative.eval u := by
    have eq := Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hu
    rw [nodal,Lagrange.eval_nodal] at eq
    exact eq.symm
  have ne : cauchy t c α Q u ≠ 0 := free_of_tangent h tan one u root
  have value : T.eval u = -(1/(α : ℂ)) * (1/cauchy t c α Q u) := by
    field_simp
    linear_combination key
  rw [slope,id,value]
  ring

/-- Scaling a direction scales its drifts. -/
theorem drift_smul (t c : Fin n → ℝ) (α : ℝ) (Q P : ℝ[X]) (r : ℝ) (m : ℕ) :
    drift t c α Q (C r * P) m = r * drift t c α Q P m := by
  rw [drift,drift,mul_left_comm r,mul_sum _ _ r]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [eval_mul,eval_C]
  ring

/-- At a point of the first 2a+1 rows without shared root, for a nonzero exponent, there
is a tangent direction with unit drift of the missing row. -/
theorem tangent_exists (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q)
    (hα : α ≠ 0) : ∃ P : ℝ[X], Tangent t c α a Q P ∧ drift t c α Q P (2*a+1) = 1 := by
  have chart : poly a (fun i => Q.coeff i) = Q := poly_coeff h.1 h.2.1
  obtain ⟨-,-,-,-,-,v,-,tan,one⟩ := arc (chart.symm ▸ h) (chart.symm ▸ free) hα
  rw [chart] at tan one
  exact ⟨_,tan,one⟩

/-- At a point of the first 2a+1 rows without shared root and with distinct complex
roots, for a nonzero exponent, the sum of 1/(Q'(u) S(u)) over the roots vanishes exactly
when a nonzero direction of degree at most 2a fixes the first 2a+1 rows to first order. -/
theorem residue_eq_zero_iff (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q)
    (hα : α ≠ 0) (sep : Q.Separable) :
    residue t c α Q = 0 ↔ ∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree < 2*a+1 ∧
      ∀ m < 2*a+1, drift t c α Q P m = 0 := by
  have hα' : -(1/(α : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hα))
  constructor
  · intro zero
    obtain ⟨P,tan,one⟩ := tangent_exists h free hα
    have top := tangent_top h tan one sep
    rw [zero,mul_zero,Complex.ofReal_eq_zero] at top
    refine ⟨P,?_,?_,tan.2⟩
    · rintro rfl
      simp [drift] at one
    · refine lt_of_le_of_ne (Nat.le_of_lt_succ tan.1) fun eq => ?_
      have lead := top
      rw [← eq,coeff_natDegree,leadingCoeff_eq_zero] at lead
      rw [lead] at one
      simp [drift] at one
  · rintro ⟨P,ne,deg,flat⟩
    have last : drift t c α Q P (2*a+1) ≠ 0 := by
      intro zero
      refine ne (regular h free hα (by omega) fun m hm => ?_)
      rcases Nat.lt_or_ge m (2*a+1) with lt | ge
      · exact flat m lt
      · obtain rfl : m = 2*a+1 := by omega
        exact zero
    have tan : Tangent t c α a Q (C (drift t c α Q P (2*a+1))⁻¹ * P) :=
      ⟨(natDegree_C_mul_le _ _).trans_lt (by omega),fun m hm => by
        rw [drift_smul,flat m hm,mul_zero]⟩
    have one : drift t c α Q (C (drift t c α Q P (2*a+1))⁻¹ * P) (2*a+1) = 1 := by
      rw [drift_smul,inv_mul_cancel₀ last]
    have top := tangent_top h tan one sep
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt deg,mul_zero,Complex.ofReal_zero] at top
    exact (mul_eq_zero.mp top.symm).resolve_left hα'

/-- If poly a (γ s) lies in the level s for all s near s₀ and γ has derivative v at s₀,
then the polynomial with coefficients v is a tangent direction at poly a (γ s₀) with
unit drift of the missing row. -/
theorem velocity {γ : ℝ → Fin (2*a+2) → ℝ} {v : Fin (2*a+2) → ℝ} {s₀ : ℝ}
    (lvl : ∀ᶠ s in 𝓝 s₀, poly a (γ s) ∈ level t c α a s) (dγ : HasDerivAt γ v s₀) :
    Tangent t c α a (poly a (γ s₀)) (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)) ∧
      drift t c α (poly a (γ s₀)) (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)) (2*a+1) = 1 := by
  have pos (j) : 0 < (poly a (γ s₀)).eval (t j) := lvl.self_of_nhds.1.2.2.1 (t j)
  have diff : HasFDerivAt (moments t c α a) (fderiv ℝ (moments t c α a) (γ s₀)) (γ s₀) :=
    ((moments_contDiffAt pos).differentiableAt one_ne_zero).hasFDerivAt
  have row (m : Fin (2*a+2)) := hasDerivAt_pi.mp (diff.comp_hasDerivAt s₀ dγ) m
  refine ⟨⟨lower_natDegree v,fun m hm => ?_⟩,?_⟩
  · refine (moments_fderiv pos v ⟨m,by omega⟩).symm.trans ?_
    refine (row ⟨m,by omega⟩).unique ((hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [lvl] with s mem
    exact mem.1.2.2.2 m hm
  · refine (moments_fderiv pos v (Fin.last (2*a+1))).symm.trans ?_
    refine (row (Fin.last (2*a+1))).unique ((hasDerivAt_id s₀).congr_of_eventuallyEq ?_)
    filter_upwards [lvl] with s mem
    exact mem.2

/-- If poly a (γ s) lies in the level s for all s near s₀, γ is differentiable at s₀
and poly a (γ s₀) has distinct complex roots, then the derivative at s₀ of the
coefficient of degree 2a+1 is -1/α times the real part of the sum of 1/(Q'(u) S(u))
over the roots. The sum is real by `residue_conj`. -/
theorem speed {γ : ℝ → Fin (2*a+2) → ℝ} {s₀ : ℝ}
    (lvl : ∀ᶠ s in 𝓝 s₀, poly a (γ s) ∈ level t c α a s) (diff : DifferentiableAt ℝ γ s₀)
    (sep : (poly a (γ s₀)).Separable) :
    HasDerivAt (fun s => γ s (Fin.last (2*a+1)))
      (-(1/α) * (residue t c α (poly a (γ s₀))).re) s₀ := by
  obtain ⟨tan,one⟩ := velocity lvl diff.hasDerivAt
  have top := congrArg Complex.re (tangent_top lvl.self_of_nhds.1 tan one sep)
  have coeff : (∑ i : Fin (2*a+2), C (deriv γ s₀ i) * X ^ (i : ℕ)).coeff (2*a+1) =
      deriv γ s₀ (Fin.last (2*a+1)) := lower_coeff (deriv γ s₀) (Fin.last (2*a+1))
  rw [coeff,Complex.ofReal_re,show -(1/(α : ℂ)) = (↑(-(1/α)) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul] at top
  exact top ▸ hasDerivAt_pi.mp diff.hasDerivAt (Fin.last (2*a+1))

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
