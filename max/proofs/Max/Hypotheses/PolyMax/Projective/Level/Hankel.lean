import Max.Hypotheses.PolyMax.Projective.Level.Speed
import Mathlib.LinearAlgebra.Vandermonde

/-! # Hankel determinants of the weights and quadrature at the roots

The drifts of a direction are -α times the Hankel matrix of the weights
c j / Q(t j)^(α+1) applied to its coefficients. By Cramer's rule the top
coefficient of a tangent direction with unit drift of the missing row is -1/α
times the ratio of the Hankel determinants of sizes 2a+1 and 2a+2. This gives
the speed of the top coefficient along a curve of levels with no condition on
the roots. Without a shared root that speed vanishes exactly when the Hankel
determinant of size 2a+1 does.

At a point of the first 2a+1 rows with distinct complex roots, the weights at
the nodes and the weights S(u)/Q'(u) at the roots u agree on polynomials of
degree at most 4a+2. Here S is the Cauchy transform. So the Hankel matrix of
size 2a+2 is diagonal at the roots, and its determinant is (-1)^(a+1) times the
product of S over the roots. Without a shared root that product is positive.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {Q P : ℝ[X]}

/-- The Hankel matrix of size k of the weights c j / Q(t j)^(α+1). -/
def gram (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun m l => ∑ j, c j * t j ^ ((m : ℕ) + l) / (Q.eval (t j))^(α+1)

/-- The drifts of a direction of degree below k are -α times the Hankel matrix of size k
applied to its coefficients. -/
theorem drift_gram {k : ℕ} (deg : P.natDegree < k) (m : Fin k) :
    drift t c α Q P m = -α * (gram t c α Q k).mulVec (fun l : Fin k => P.coeff l) m := by
  rw [drift,Matrix.mulVec,dotProduct]
  congr 1
  simp only [gram,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_eq_sum_range' deg,← Fin.sum_univ_eq_sum_range (fun l => P.coeff l * t j ^ l) k,
    mul_sum,sum_mul,sum_div]
  exact sum_congr rfl fun l _ => by
    rw [pow_add]
    ring

/-- For a tangent direction P with unit drift of the missing row, the Hankel determinant
of size 2a+2 times the coefficient of degree 2a+1 of P is -1/α times the Hankel determinant
of size 2a+1. -/
theorem tangent_gram (tan : Tangent t c α a Q P) (one : drift t c α Q P (2*a+1) = 1) :
    (gram t c α Q (2*a+2)).det * P.coeff (2*a+1) =
      -(1/α) * (gram t c α Q (2*a+1)).det := by
  have hα : α ≠ 0 := by
    rintro rfl
    simp [drift] at one
  let A := gram t c α Q (2*a+2)
  let p : Fin (2*a+2) → ℝ := fun l => P.coeff l
  have image : A.mulVec p = Pi.single (Fin.last (2*a+1)) (-(1/α)) := by
    funext m
    have d := drift_gram (t := t) (c := c) (α := α) (Q := Q) tan.1 m
    rcases eq_or_ne m (Fin.last (2*a+1)) with rfl | ne
    · rw [Pi.single_eq_same]
      have top : drift t c α Q P ((Fin.last (2*a+1) : Fin (2*a+2)) : ℕ) = 1 := one
      rw [top] at d
      field_simp
      linarith
    · rw [Pi.single_eq_of_ne ne]
      have low : (m : ℕ) < 2*a+1 :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt) (Fin.val_ne_of_ne ne)
      rw [tan.2 m low] at d
      exact (mul_eq_zero.mp d.symm).resolve_left (neg_ne_zero.mpr hα)
  have cramer : A.det • p = A.adjugate.mulVec (A.mulVec p) := by
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  have minor : A.submatrix (Fin.last (2*a+1)).succAbove (Fin.last (2*a+1)).succAbove =
      gram t c α Q (2*a+1) := by
    ext m l
    simp [A,gram]
  have last := congrFun cramer (Fin.last (2*a+1))
  rw [image,Matrix.mulVec_single,Pi.smul_apply,Pi.smul_apply,Matrix.col_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix,minor] at last
  simp only [smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op] at last
  rw [← two_mul,pow_mul,neg_one_sq,one_pow,one_mul] at last
  exact last.trans (mul_comm _ _)

/-- At a point of the first 2a+1 rows without shared root, for a nonzero exponent, the
Hankel determinant of size 2a+2 does not vanish. -/
theorem gram_det_ne (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q)
    (hα : α ≠ 0) : (gram t c α Q (2*a+2)).det ≠ 0 := by
  intro zero
  obtain ⟨p,ne,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  have coeff : (fun l : Fin (2*a+2) =>
      (∑ i : Fin (2*a+2), C (p i) * X ^ (i : ℕ)).coeff l) = p :=
    funext fun l => lower_coeff p l
  have none := regular h free hα (lower_natDegree p) fun m hm => by
    rw [drift_gram (lower_natDegree p) ⟨m,hm⟩,coeff,eq,Pi.zero_apply,mul_zero]
  refine ne (funext fun l => ?_)
  rw [← lower_coeff p l,none,coeff_zero]
  rfl

/-- At a point of the first 2a+1 rows without shared root, for a nonzero exponent, there
is a tangent direction with unit drift of the missing row and vanishing coefficient of
degree 2a+1 exactly when the Hankel determinant of size 2a+1 vanishes. -/
theorem turn_iff_gram (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q)
    (hα : α ≠ 0) :
    (∃ P, Tangent t c α a Q P ∧ drift t c α Q P (2*a+1) = 1 ∧ P.coeff (2*a+1) = 0) ↔
      (gram t c α Q (2*a+1)).det = 0 := by
  have scale : -(1/α) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hα)
  constructor
  · rintro ⟨P,tan,one,zero⟩
    have key := tangent_gram tan one
    rw [zero,mul_zero] at key
    exact (mul_eq_zero.mp key.symm).resolve_left scale
  · intro zero
    obtain ⟨P,tan,one⟩ := tangent_exists h free hα
    have key := tangent_gram tan one
    rw [zero,mul_zero] at key
    exact ⟨P,tan,one,(mul_eq_zero.mp key).resolve_left (gram_det_ne h free hα)⟩

/-- If poly a (γ s) lies in the level s for all s near s₀ and γ is differentiable at s₀,
then the derivative at s₀ of the coefficient of degree 2a+1 is -1/α times the ratio of
the Hankel determinants of sizes 2a+1 and 2a+2 of the weights of poly a (γ s₀). The
larger determinant does not vanish there. -/
theorem speed_gram {γ : ℝ → Fin (2*a+2) → ℝ} {s₀ : ℝ}
    (lvl : ∀ᶠ s in 𝓝 s₀, poly a (γ s) ∈ level t c α a s) (diff : DifferentiableAt ℝ γ s₀) :
    (gram t c α (poly a (γ s₀)) (2*a+2)).det ≠ 0 ∧
      HasDerivAt (fun s => γ s (Fin.last (2*a+1)))
        (-(1/α) * ((gram t c α (poly a (γ s₀)) (2*a+1)).det /
          (gram t c α (poly a (γ s₀)) (2*a+2)).det)) s₀ := by
  obtain ⟨tan,one⟩ := velocity lvl diff.hasDerivAt
  have hα : α ≠ 0 := by
    rintro rfl
    simp [drift] at one
  have mem := lvl.self_of_nhds.1
  have ne := gram_det_ne mem (free_of_tangent mem tan one) hα
  have top := tangent_gram tan one
  have coeff : (∑ i : Fin (2*a+2), C (deriv γ s₀ i) * X ^ (i : ℕ)).coeff (2*a+1) =
      deriv γ s₀ (Fin.last (2*a+1)) := lower_coeff (deriv γ s₀) (Fin.last (2*a+1))
  rw [coeff] at top
  have value : deriv γ s₀ (Fin.last (2*a+1)) = -(1/α) *
      ((gram t c α (poly a (γ s₀)) (2*a+1)).det / (gram t c α (poly a (γ s₀)) (2*a+2)).det) := by
    rw [← mul_div_assoc,eq_div_iff ne,mul_comm]
    exact top
  exact ⟨ne,value ▸ hasDerivAt_pi.mp diff.hasDerivAt (Fin.last (2*a+1))⟩

/-- At a point of the first 2a+1 rows whose complex roots are distinct, the weights
c j / Q(t j)^(α+1) at the nodes and the weights S(u)/Q'(u) at the roots u of Q give the
same sums of the values of every complex polynomial of degree at most 4a+2. -/
theorem quadrature (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (sep : Q.Separable) {F : ℂ[X]}
    (deg : F.natDegree < 4*a+3) :
    ∑ j, (↑(c j / (Q.eval (t j))^(α+1)) : ℂ) * F.eval (t j : ℂ) =
      ∑ u ∈ (Q.map Complex.ofRealHom).roots.toFinset,
        F.eval u * cauchy t c α Q u / (Q.map Complex.ofRealHom).derivative.eval u := by
  obtain ⟨monic,size,pos,rows⟩ := h
  let S := Q.map Complex.ofRealHom
  have mS : S.Monic := monic.map _
  have dS : S.natDegree = 2*a+2 := (natDegree_map _).trans size
  have nodup : S.roots.Nodup := nodup_roots sep.map
  have nodal := nodal_roots mS nodup
  have card : S.roots.toFinset.card = 2*a+2 := by
    rw [Multiset.toFinset_card_of_nodup nodup,IsAlgClosed.card_roots_eq_natDegree,dS]
  let E := F /ₘ S
  let R := F %ₘ S
  have dE : E.natDegree < 2*a+1 := by
    change (F /ₘ S).natDegree < _
    rw [natDegree_divByMonic F mS,dS]
    omega
  have dR : R.degree < S.roots.toFinset.card := by
    rw [card,← dS,← degree_eq_natDegree mS.ne_zero]
    exact degree_modByMonic_lt F mS
  have split (v : ℂ) : F.eval v = R.eval v + S.eval v * E.eval v := by
    conv_lhs => rw [← modByMonic_add_div F S,eval_add,eval_mul]
  have root {u : ℂ} (hu : u ∈ S.roots.toFinset) : S.eval u = 0 :=
    (mem_roots mS.ne_zero).mp (Multiset.mem_toFinset.mp hu)
  have value {u : ℂ} (hu : u ∈ S.roots.toFinset) : R.eval u = F.eval u := by
    rw [split,root hu,zero_mul,add_zero]
  have term (j) : (↑(c j / (Q.eval (t j))^(α+1)) : ℂ) * F.eval (t j : ℂ) =
      (↑(c j / (Q.eval (t j))^α) : ℂ) * E.eval (t j : ℂ) +
      ∑ u ∈ S.roots.toFinset, F.eval u / S.derivative.eval u *
        ((↑(c j / Q.eval (t j) ^ α) : ℂ) / ((t j : ℂ) - u)) := by
    have pj := (pos (t j)).ne'
    have qj := Complex.ofReal_ne_zero.mpr pj
    have rj := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (pos (t j)) α).ne'
    have eS : S.eval (t j : ℂ) = (↑(Q.eval (t j)) : ℂ) := eval_map_apply Complex.ofRealHom (t j)
    have off (u : ℂ) (hu : u ∈ S.roots.toFinset) : (t j : ℂ) ≠ id u := by
      rintro eq
      exact qj (eS ▸ (show S.eval (t j : ℂ) = 0 from eq ▸ root hu))
    have inter : R.eval (t j : ℂ) = (↑(Q.eval (t j)) : ℂ) *
        ∑ u ∈ S.roots.toFinset, F.eval u / S.derivative.eval u / ((t j : ℂ) - u) := by
      conv_lhs => rw [Lagrange.eq_interpolate (v := id) (Set.injOn_id _) dR,
        Lagrange.eval_interpolate_not_at_node _ off,nodal,eS]
      refine congrArg _ (sum_congr rfl fun u hu => ?_)
      rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hu,nodal,id,value hu]
      ring
    rw [split,inter,eS,Real.rpow_add_one pj,mul_sum]
    push_cast
    rw [mul_add,mul_sum,add_comm]
    refine congrArg₂ _ ?_ (sum_congr rfl fun u _ => ?_)
    · field_simp
    · field_simp
  simp_rw [term]
  rw [sum_add_distrib,rows_test rows dE,zero_add,sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_sum,cauchy]
  ring

private theorem vandermonde_sq {K : Type*} [Field K] {N : ℕ} (r : Fin N → K) :
    (∏ i, ∏ j ∈ Ioi i, (r j - r i))^2 =
      (-1)^(N*(N-1)/2) * ∏ i, ∏ j ∈ univ.erase i, (r i - r j) := by
  have split (i : Fin N) : ∏ j ∈ univ.erase i, (r i - r j) =
      (∏ j ∈ Iio i, (r i - r j)) * ∏ j ∈ Ioi i, (r i - r j) := by
    rw [← prod_union (disjoint_left.mpr fun j hj hj' =>
      lt_asymm (mem_Iio.mp hj) (mem_Ioi.mp hj'))]
    refine prod_congr ?_ fun _ _ => rfl
    ext j
    simp [lt_or_lt_iff_ne,eq_comm]
  have lower : ∏ i, ∏ j ∈ Iio i, (r i - r j) = ∏ i, ∏ j ∈ Ioi i, (r j - r i) :=
    prod_comm' fun i j => by simp
  have upper : ∏ i, ∏ j ∈ Ioi i, (r i - r j) =
      (-1)^(N*(N-1)/2) * ∏ i, ∏ j ∈ Ioi i, (r j - r i) := by
    have flip (i : Fin N) : ∏ j ∈ Ioi i, (r i - r j) =
        (-1)^(N-1-(i : ℕ)) * ∏ j ∈ Ioi i, (r j - r i) := by
      rw [← Fin.card_Ioi,← prod_const,← prod_mul_distrib]
      exact prod_congr rfl fun j _ => by ring
    simp_rw [flip]
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun i => N-1-i) N,sum_range_reflect (fun i => i) N,
      sum_range_id]
  have sq : ((-1 : K)^(N*(N-1)/2))^2 = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]
  simp_rw [split]
  rw [prod_mul_distrib,lower,upper]
  linear_combination (-(∏ i, ∏ j ∈ Ioi i, (r j - r i))^2) * sq

/-- At a point of the first 2a+1 rows whose complex roots are distinct, the Hankel
determinant of size 2a+2 is (-1)^(a+1) times the product of the Cauchy transform over
the roots. -/
theorem gram_det (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (sep : Q.Separable) :
    (↑(gram t c α Q (2*a+2)).det : ℂ) =
      (-1)^(a+1) * ∏ u ∈ (Q.map Complex.ofRealHom).roots.toFinset, cauchy t c α Q u := by
  let S := Q.map Complex.ofRealHom
  have mS : S.Monic := h.1.map _
  have dS : S.natDegree = 2*a+2 := (natDegree_map _).trans h.2.1
  have nodup : S.roots.Nodup := nodup_roots sep.map
  have card : S.roots.toFinset.card = 2*a+2 := by
    rw [Multiset.toFinset_card_of_nodup nodup,IsAlgClosed.card_roots_eq_natDegree,dS]
  let e : Fin (2*a+2) ≃ S.roots.toFinset := (S.roots.toFinset.equivFinOfCardEq card).symm
  let r : Fin (2*a+2) → ℂ := fun i => e i
  have inj : Function.Injective r := Subtype.val_injective.comp e.injective
  have index (f : ℂ → ℂ) : ∑ u ∈ S.roots.toFinset, f u = ∑ i, f (r i) :=
    (sum_coe_sort S.roots.toFinset f).symm.trans (Equiv.sum_comp e fun u => f u).symm
  have indexProd {M : Type} [CommMonoid M] (f : ℂ → M) :
      ∏ u ∈ S.roots.toFinset, f u = ∏ i, f (r i) :=
    (prod_coe_sort S.roots.toFinset f).symm.trans (Equiv.prod_comp e fun u => f u).symm
  have nodal : Lagrange.nodal univ r = S := by
    rw [← nodal_roots mS nodup,Lagrange.nodal_eq,Lagrange.nodal_eq]
    exact (indexProd fun u => X - C (id u)).symm
  let δ : Fin (2*a+2) → ℂ := fun i => cauchy t c α Q (r i) / S.derivative.eval (r i)
  have fact : (gram t c α Q (2*a+2)).map Complex.ofRealHom =
      (Matrix.vandermonde r).transpose * Matrix.diagonal δ * Matrix.vandermonde r := by
    ext m k
    have q := quadrature h sep (F := X ^ ((m : ℕ) + k)) (by
      rw [natDegree_X_pow]
      omega)
    simp only [eval_pow,eval_X] at q
    rw [index] at q
    have cast : Complex.ofRealHom (gram t c α Q (2*a+2) m k) =
        ∑ j, (↑(c j / (Q.eval (t j))^(α+1)) : ℂ) * (t j : ℂ) ^ ((m : ℕ) + k) := by
      simp only [gram,Matrix.of_apply,Complex.ofRealHom_eq_coe]
      push_cast
      exact sum_congr rfl fun j _ => by ring
    rw [Matrix.map_apply,cast,q,Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.vandermonde_apply,
      Matrix.vandermonde_apply,pow_add]
    ring
  have slope (i : Fin (2*a+2)) :
      S.derivative.eval (r i) = ∏ j ∈ univ.erase i, (r i - r j) := by
    have eq := Lagrange.eval_nodal_derivative_eval_node_eq (v := r) (mem_univ i)
    rwa [nodal,Lagrange.eval_nodal] at eq
  have ne : ∏ i, ∏ j ∈ univ.erase i, (r i - r j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (inj.ne (ne_of_mem_erase hj).symm)
  have sign : (-1 : ℂ)^((2*a+2)*(2*a+2-1)/2) = (-1)^(a+1) := by
    rw [show (2*a+2)*(2*a+2-1) = 2*((2*a+1)*(a+1)) by
      rw [show 2*a+2-1 = 2*a+1 by omega]
      ring,Nat.mul_div_cancel_left _ two_pos,pow_mul,Odd.neg_one_pow ⟨a,rfl⟩]
  have sq := vandermonde_sq r
  rw [sign] at sq
  have det := congrArg Matrix.det fact
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,
    Matrix.det_vandermonde] at det
  have lhs : ((gram t c α Q (2*a+2)).map Complex.ofRealHom).det =
      (↑(gram t c α Q (2*a+2)).det : ℂ) := (RingHom.map_det Complex.ofRealHom _).symm
  rw [lhs] at det
  have prod : ∏ i, δ i = (∏ i, cauchy t c α Q (r i)) / ∏ i, ∏ j ∈ univ.erase i, (r i - r j) := by
    rw [← prod_congr rfl fun i _ => slope i,← prod_div_distrib]
  rw [det,prod,indexProd]
  field_simp
  linear_combination (∏ i, cauchy t c α Q (r i)) * sq

/-- Without a shared root the product of the Cauchy transform over the distinct complex
roots of a point of the first 2a+1 rows is a positive real number. -/
theorem cauchy_prod (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∏ u ∈ (Q.map Complex.ofRealHom).roots.toFinset, cauchy t c α Q u = (ρ : ℂ) := by
  let S := Q.map Complex.ofRealHom
  have mS : S.Monic := h.1.map _
  have root {u : ℂ} (hu : u ∈ S.roots.toFinset) : S.eval u = 0 :=
    (mem_roots mS.ne_zero).mp (Multiset.mem_toFinset.mp hu)
  have mem {u : ℂ} (zero : S.eval u = 0) : u ∈ S.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots mS.ne_zero).mpr zero)
  have offReal {u : ℂ} (hu : u ∈ S.roots.toFinset) : u.im ≠ 0 := by
    intro real
    have eq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using real)
    have zero := root hu
    rw [eq] at zero
    have bad := (eval_map_apply (p := Q) Complex.ofRealHom u.re).symm.trans zero
    exact (h.2.2.1 u.re).ne' (Complex.ofReal_eq_zero.mp bad)
  have closed {u : ℂ} (hu : u ∈ S.roots.toFinset) : conj u ∈ S.roots.toFinset :=
    mem (by rw [eval_conj,root hu,map_zero])
  let z := ∏ u ∈ S.roots.toFinset.filter (fun u => 0 < u.im), cauchy t c α Q u
  have lower : ∏ u ∈ S.roots.toFinset.filter (fun u => ¬ 0 < u.im), cauchy t c α Q u =
      conj z := by
    rw [map_prod]
    refine prod_nbij' conj conj (fun u hu => ?_) (fun u hu => ?_)
      (fun u _ => Complex.conj_conj u) (fun u _ => Complex.conj_conj u)
      fun u _ => by rw [← cauchy_conj,Complex.conj_conj]
    · obtain ⟨hs,him⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨closed hs,?_⟩
      rw [Complex.conj_im]
      rcases lt_or_gt_of_ne (offReal hs) with neg | pos
      · linarith
      · exact absurd pos him
    · obtain ⟨hs,him⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨closed hs,?_⟩
      rw [Complex.conj_im]
      linarith
  refine ⟨Complex.normSq z,Complex.normSq_pos.mpr ?_,?_⟩
  · exact prod_ne_zero_iff.mpr fun u hu => free u (root (mem_filter.mp hu).1)
  · rw [← prod_filter_mul_prod_filter_not S.roots.toFinset (fun u => 0 < u.im),lower,
      Complex.mul_conj]

/-- At a point of the first 2a+1 rows without shared root and with distinct complex roots,
the Hankel determinant of size 2a+2 has the sign (-1)^(a+1). -/
theorem gram_det_sign (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q)
    (sep : Q.Separable) : 0 < (-1)^(a+1) * (gram t c α Q (2*a+2)).det := by
  obtain ⟨ρ,pos,eq⟩ := cauchy_prod h free
  have det : (gram t c α Q (2*a+2)).det = (-1)^(a+1) * ρ := by
    have cast := gram_det h sep
    rw [eq] at cast
    exact_mod_cast cast
  rw [det,← mul_assoc,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
  exact pos

/-- At a point of the first 2a+1 rows without shared root and with distinct complex roots,
for a nonzero exponent, the Hankel determinant of size 2a+1 is the Hankel determinant of
size 2a+2 times the real part of the sum of 1/(Q'(u) S(u)) over the roots. The sum is real
by `residue_conj`. -/
theorem gram_residue (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (free : Free t c α Q)
    (hα : α ≠ 0) (sep : Q.Separable) :
    (gram t c α Q (2*a+1)).det = (gram t c α Q (2*a+2)).det * (residue t c α Q).re := by
  obtain ⟨P,tan,one⟩ := tangent_exists h free hα
  have top := congrArg Complex.re (tangent_top h tan one sep)
  rw [Complex.ofReal_re,show -(1/(α : ℂ)) = (↑(-(1/α)) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul] at top
  have cramer := tangent_gram tan one
  rw [top] at cramer
  have scale : -(1/α) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero hα)
  exact (mul_left_cancel₀ scale (by linear_combination cramer)).symm

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
