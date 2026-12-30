import Max.Hypotheses.PolyMax.Projective.Level.Speed

/-! # The next row and the real zeros of the Cauchy transform along the levels

Along a curve of levels parametrized by the missing row s, the row of degree
2a+2 has derivative -(A + α s A'), where A is the coefficient of degree 2a+1.
So the row of degree 2a+2 plus α s A has derivative (α-1) A, and between two
points of an arc of positive levels where A takes the same value e, the row
of degree 2a+2 has derivative -e somewhere.

The Cauchy transform S of the weights at a fixed real point u off the nodes is
differentiable along the curve, and Q(u) times its derivative is
-1 - α P(u) S(u), where P is the velocity. So a real zero of S that is followed
differentiably along the curve has speed 1/(Q S'), which never vanishes. When
a polynomial F of degree at most 2a+2 has the sign of the charge at every node,
F S' is positive at every real zero of S off the nodes, and the zero moves in
the direction of the sign of F.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Filter Topology Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n a : ℕ} {t c : Fin n → ℝ} {α : ℝ} {Q P : ℝ[X]}
variable {γ : ℝ → Fin (2*a+2) → ℝ} {v : Fin (2*a+2) → ℝ} {s₀ : ℝ}

/-- At a point of the first 2a+1 rows, a tangent direction P with unit drift of the
missing row moves the row of degree 2a+2 by -(A + α s p). Here A and p are the
coefficients of degree 2a+1 of Q and P, and s is the missing row. -/
theorem tangent_next (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    (one : drift t c α Q P (2*a+1) = 1) :
    drift t c α Q P (2*a+2) =
      -(Q.coeff (2*a+1) + α * top t c α a Q * P.coeff (2*a+1)) := by
  obtain ⟨monic,size,pos,rows⟩ := h
  have lead : Q.coeff (2*a+2) = 1 := by
    rw [show 2*a+2 = Q.natDegree by omega,coeff_natDegree,monic.leadingCoeff]
  have row (i : ℕ) : ∑ j, c j / (Q.eval (t j))^α * t j ^ i =
      ∑ j, c j * t j ^ i / (Q.eval (t j))^α :=
    sum_congr rfl fun j _ => by ring
  have cancel : ∑ j, c j * P.eval (t j) * Q.eval (t j) / (Q.eval (t j))^(α+1) =
      ∑ j, c j / (Q.eval (t j))^α * P.eval (t j) :=
    sum_congr rfl fun j _ => by
      have pj := (pos (t j)).ne'
      have rj := (Real.rpow_pos_of_pos (pos (t j)) α).ne'
      rw [Real.rpow_add_one pj]
      field_simp
  have left : ∑ j, c j * P.eval (t j) * Q.eval (t j) / (Q.eval (t j))^(α+1) =
      P.coeff (2*a+1) * top t c α a Q := by
    rw [cancel,sum_eval t _ P tan.1,sum_range_succ,sum_eq_zero fun i hi => by
      rw [row,rows i (mem_range.mp hi),mul_zero],zero_add,row,top]
  have right : ∑ i ∈ range (2*a+3), Q.coeff i * drift t c α Q P i =
      Q.coeff (2*a+1) + drift t c α Q P (2*a+2) := by
    rw [sum_range_succ,sum_range_succ,sum_eq_zero fun i hi => by
      rw [tan.2 i (mem_range.mp hi),mul_zero],zero_add,one,mul_one,lead,one_mul]
  have test := drift_eval t c α Q P (R := Q) (k := 2*a+3) (by omega)
  rw [left,right] at test
  linear_combination (-1 : ℝ) * test

/-- The coefficient of degree 2a+1 of a polynomial of the chart. -/
theorem poly_top (q : Fin (2*a+2) → ℝ) : (poly a q).coeff (2*a+1) = q (Fin.last (2*a+1)) := by
  rw [poly,coeff_add,coeff_X_pow,if_neg (by omega),zero_add]
  exact lower_coeff q (Fin.last (2*a+1))

/-- If γ has derivative v at s₀, then the value of poly a (γ s) at a point x has
derivative at s₀ the value at x of the polynomial with coefficients v. -/
theorem poly_hasDerivAt (dγ : HasDerivAt γ v s₀) (x : ℝ) :
    HasDerivAt (fun s => (poly a (γ s)).eval x)
      ((∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)).eval x) s₀ := by
  simp only [poly_eval,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact (HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_pi.mp dγ i).mul_const (x ^ (i : ℕ))).const_add _

private theorem inverse_hasDerivAt (dγ : HasDerivAt γ v s₀) {x : ℝ}
    (pos : 0 < (poly a (γ s₀)).eval x) (w α : ℝ) :
    HasDerivAt (fun s => w / ((poly a (γ s)).eval x)^α)
      (-α * (w * (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)).eval x /
        ((poly a (γ s₀)).eval x)^(α+1))) s₀ := by
  have pw := Real.rpow_pos_of_pos pos α
  have h := (hasDerivAt_const s₀ w).div
    ((poly_hasDerivAt dγ x).rpow_const (p := α) (Or.inl pos.ne')) pw.ne'
  refine h.congr_deriv ?_
  rw [Real.rpow_sub_one pos.ne',Real.rpow_add_one pos.ne']
  field_simp
  ring

/-- If γ has derivative v at s₀ and poly a (γ s₀) is positive at the nodes, then every row
of poly a (γ s) has derivative at s₀ the drift at poly a (γ s₀) of the polynomial with
coefficients v. -/
theorem moment_hasDerivAt (dγ : HasDerivAt γ v s₀)
    (pos : ∀ j, 0 < (poly a (γ s₀)).eval (t j)) (m : ℕ) :
    HasDerivAt (fun s => moment t c α (poly a (γ s)) m)
      (drift t c α (poly a (γ s₀)) (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)) m) s₀ := by
  rw [drift,mul_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  refine (inverse_hasDerivAt dγ (pos j) (c j * t j ^ m) α).congr_deriv ?_
  ring

/-- If poly a (γ s) lies in the level s for all s near s₀ and γ is differentiable at s₀,
then the row of degree 2a+2 has derivative -(A + α s₀ A') at s₀, where A is the coefficient
of degree 2a+1 at s₀ and A' its derivative at s₀. -/
theorem next (lvl : ∀ᶠ s in 𝓝 s₀, poly a (γ s) ∈ level t c α a s)
    (diff : DifferentiableAt ℝ γ s₀) :
    HasDerivAt (fun s => moment t c α (poly a (γ s)) (2*a+2))
      (-(γ s₀ (Fin.last (2*a+1)) + α * s₀ * deriv γ s₀ (Fin.last (2*a+1)))) s₀ := by
  obtain ⟨tan,one⟩ := velocity lvl diff.hasDerivAt
  have mem := lvl.self_of_nhds
  have h := moment_hasDerivAt (c := c) (α := α) diff.hasDerivAt
    (fun j => mem.1.2.2.1 (t j)) (2*a+2)
  have coeff : (∑ i : Fin (2*a+2), C (deriv γ s₀ i) * X ^ (i : ℕ)).coeff (2*a+1) =
      deriv γ s₀ (Fin.last (2*a+1)) := lower_coeff (deriv γ s₀) (Fin.last (2*a+1))
  rw [tangent_next mem.1 tan one,poly_top,mem.2,coeff] at h
  exact h

/-- If poly a (γ s) lies in the level s for all s near s₀ and γ is differentiable at s₀,
then the row of degree 2a+2 plus α s A, with A the coefficient of degree 2a+1, has
derivative (α-1) A at s₀. -/
theorem action (lvl : ∀ᶠ s in 𝓝 s₀, poly a (γ s) ∈ level t c α a s)
    (diff : DifferentiableAt ℝ γ s₀) :
    HasDerivAt (fun s => moment t c α (poly a (γ s)) (2*a+2) + α * s * γ s (Fin.last (2*a+1)))
      ((α-1) * γ s₀ (Fin.last (2*a+1))) s₀ := by
  have top := hasDerivAt_pi.mp diff.hasDerivAt (Fin.last (2*a+1))
  refine ((next lvl diff).add (((hasDerivAt_id' s₀).const_mul α).mul top)).congr_deriv ?_
  ring

/-- Let 0 < s₁ < s₂, and for every s in [s₁, s₂] let γ be differentiable at s with
poly a (γ r) in the level r for all r near s. If the coefficient of degree 2a+1 takes the
same value e at s₁ and at s₂, then the row of degree 2a+2 has derivative -e at some s
strictly between. -/
theorem rolle {s₁ s₂ e : ℝ} (pos : 0 < s₁) (lt : s₁ < s₂)
    (lvl : ∀ s ∈ Set.Icc s₁ s₂, ∀ᶠ r in 𝓝 s, poly a (γ r) ∈ level t c α a r)
    (diff : ∀ s ∈ Set.Icc s₁ s₂, DifferentiableAt ℝ γ s)
    (e₁ : γ s₁ (Fin.last (2*a+1)) = e) (e₂ : γ s₂ (Fin.last (2*a+1)) = e) :
    ∃ s ∈ Set.Ioo s₁ s₂, HasDerivAt (fun r => moment t c α (poly a (γ r)) (2*a+2)) (-e) s := by
  have hα : α ≠ 0 := by
    have m₁ := Set.left_mem_Icc.mpr lt.le
    obtain ⟨-,one⟩ := velocity (lvl s₁ m₁) (diff s₁ m₁).hasDerivAt
    rintro rfl
    simp [drift] at one
  have hf (r : ℝ) (hr : r ∈ Set.Icc s₁ s₂) :
      HasDerivAt (fun r => r ^ (1/α) * (γ r (Fin.last (2*a+1)) - e))
        (1/α * r ^ (1/α-1) * (γ r (Fin.last (2*a+1)) - e) +
          r ^ (1/α) * deriv γ r (Fin.last (2*a+1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl (pos.trans_le hr.1).ne')).mul
      ((hasDerivAt_pi.mp (diff r hr).hasDerivAt (Fin.last (2*a+1))).sub_const e)
  obtain ⟨s,hs,crit⟩ := exists_hasDerivAt_eq_zero lt
    (fun r hr => (hf r hr).continuousAt.continuousWithinAt)
    (by rw [e₁,e₂,sub_self,mul_zero,mul_zero]) fun r hr => hf r (Set.Ioo_subset_Icc_self hr)
  have mem := Set.Ioo_subset_Icc_self hs
  have sp : 0 < s := pos.trans hs.1
  have pw := Real.rpow_pos_of_pos sp (1/α)
  have scale : s ^ (1/α) *
      (γ s (Fin.last (2*a+1)) - e + α * s * deriv γ s (Fin.last (2*a+1))) =
      α * s * (1/α * s ^ (1/α-1) * (γ s (Fin.last (2*a+1)) - e) +
        s ^ (1/α) * deriv γ s (Fin.last (2*a+1))) := by
    rw [Real.rpow_sub_one sp.ne']
    field_simp
  rw [crit,mul_zero] at scale
  have zero := (mul_eq_zero.mp scale).resolve_left pw.ne'
  have value : -(γ s (Fin.last (2*a+1)) + α * s * deriv γ s (Fin.last (2*a+1))) = -e := by
    linarith
  exact ⟨s,hs,value ▸ next (lvl s mem) (diff s mem)⟩

/-- The Cauchy transform of the weights c j / Q(t j)^α at a real point u. -/
def transform (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) (u : ℝ) : ℝ :=
  ∑ j, c j / Q.eval (t j) ^ α / (t j - u)

/-- The sum of the weights c j / Q(t j)^α over (t j - u)^2 at a real point u. Off the
nodes it is the derivative in u of the Cauchy transform, by `slope_hasDerivAt`. -/
def slope (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) (u : ℝ) : ℝ :=
  ∑ j, c j / Q.eval (t j) ^ α / (t j - u)^2

/-- Off the nodes the Cauchy transform of the weights has derivative its slope. -/
theorem slope_hasDerivAt (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) {u : ℝ} (off : ∀ j, t j ≠ u) :
    HasDerivAt (transform t c α Q) (slope t c α Q u) u := by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have gap := sub_ne_zero.mpr (off j)
  have den : HasDerivAt (fun x => t j - x) (0 - 1) u :=
    (hasDerivAt_const u (t j)).sub (hasDerivAt_id' u)
  refine ((hasDerivAt_const u (c j / Q.eval (t j) ^ α)).div den gap).congr_deriv ?_
  generalize c j / Q.eval (t j) ^ α = ν
  field_simp
  ring

/-- First-order change of the Cauchy transform at a real point u when Q moves in the
direction P. -/
def flow (t c : Fin n → ℝ) (α : ℝ) (Q P : ℝ[X]) (u : ℝ) : ℝ :=
  -α * ∑ j, c j * P.eval (t j) / (Q.eval (t j))^(α+1) / (t j - u)

/-- The complex Cauchy transform at a real point is the real one. -/
theorem cauchy_ofReal (t c : Fin n → ℝ) (α : ℝ) (Q : ℝ[X]) (u : ℝ) :
    cauchy t c α Q (u : ℂ) = (↑(transform t c α Q u) : ℂ) := by
  rw [cauchy,transform]
  push_cast
  rfl

/-- At a point of the first 2a+1 rows and a real point u off the nodes, a tangent
direction P with unit drift of the missing row satisfies α P(u) S(u) + Q(u) S'(u) = -1,
where S is the Cauchy transform of the weights and S' its first-order change in the
direction P. -/
theorem tangent_flow (h : Q ∈ Phase.rows t c α (a+1) (2*a+1)) (tan : Tangent t c α a Q P)
    (one : drift t c α Q P (2*a+1) = 1) {u : ℝ} (off : ∀ j, t j ≠ u) :
    α * P.eval u * transform t c α Q u + Q.eval u * flow t c α Q P u = -1 := by
  have key := tangent_cauchy h tan one (u := (u : ℂ)) fun j => by exact_mod_cast off j
  have eP : (P.map Complex.ofRealHom).eval (u : ℂ) = (↑(P.eval u) : ℂ) :=
    eval_map_apply Complex.ofRealHom u
  have eQ : (Q.map Complex.ofRealHom).eval (u : ℂ) = (↑(Q.eval u) : ℂ) :=
    eval_map_apply Complex.ofRealHom u
  rw [eP,eQ,cauchy_ofReal] at key
  have real : α * P.eval u * transform t c α Q u - α * Q.eval u *
      ∑ j, c j * P.eval (t j) / (Q.eval (t j))^(α+1) / (t j - u) = -1 := by
    exact_mod_cast key
  rw [flow]
  linear_combination real

/-- If γ has derivative v at s₀ and poly a (γ s₀) is positive at the nodes, then the
Cauchy transform of the weights of poly a (γ s) at a fixed real point u has derivative at
s₀ its first-order change at poly a (γ s₀) in the direction of the polynomial with
coefficients v. -/
theorem transform_hasDerivAt (dγ : HasDerivAt γ v s₀)
    (pos : ∀ j, 0 < (poly a (γ s₀)).eval (t j)) (u : ℝ) :
    HasDerivAt (fun s => transform t c α (poly a (γ s)) u)
      (flow t c α (poly a (γ s₀)) (∑ i : Fin (2*a+2), C (v i) * X ^ (i : ℕ)) u) s₀ := by
  have eq : (fun s => transform t c α (poly a (γ s)) u) =
      fun s => ∑ j, c j / (t j - u) / ((poly a (γ s)).eval (t j))^α :=
    funext fun s => sum_congr rfl fun j _ => by ring
  rw [eq,flow,mul_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  refine (inverse_hasDerivAt dγ (pos j) (c j / (t j - u)) α).congr_deriv ?_
  ring

/-- Speed of a real zero of the Cauchy transform. Let poly a (γ s) lie in the level s for
all s near s₀, with γ differentiable at s₀. Let η have derivative η' at s₀, with η s a zero
of the Cauchy transform of the weights of poly a (γ s) for all s near s₀, and η s₀ not a
node. Then η' S'(η s₀) Q(η s₀) = 1, where S' is the slope of the Cauchy transform and Q is
poly a (γ s₀). -/
theorem root_speed {η : ℝ → ℝ} {η' : ℝ}
    (lvl : ∀ᶠ s in 𝓝 s₀, poly a (γ s) ∈ level t c α a s) (diff : DifferentiableAt ℝ γ s₀)
    (dη : HasDerivAt η η' s₀) (off : ∀ j, t j ≠ η s₀)
    (zero : ∀ᶠ s in 𝓝 s₀, transform t c α (poly a (γ s)) (η s) = 0) :
    η' * slope t c α (poly a (γ s₀)) (η s₀) * (poly a (γ s₀)).eval (η s₀) = 1 := by
  obtain ⟨tan,one⟩ := velocity lvl diff.hasDerivAt
  have mem := lvl.self_of_nhds.1
  have term (j : Fin n) :
      HasDerivAt (fun s => c j / (poly a (γ s)).eval (t j) ^ α / (t j - η s))
        (-α * (c j * (∑ i : Fin (2*a+2), C (deriv γ s₀ i) * X ^ (i : ℕ)).eval (t j) /
          ((poly a (γ s₀)).eval (t j))^(α+1) / (t j - η s₀)) +
          c j / (poly a (γ s₀)).eval (t j) ^ α / (t j - η s₀)^2 * η') s₀ := by
    have gap := sub_ne_zero.mpr (off j)
    have den : HasDerivAt (fun s => t j - η s) (0 - η') s₀ := (hasDerivAt_const s₀ (t j)).sub dη
    have h := (inverse_hasDerivAt diff.hasDerivAt (mem.2.2.1 (t j)) (c j) α).div den gap
    refine h.congr_deriv ?_
    generalize c j / (poly a (γ s₀)).eval (t j) ^ α = ν
    generalize c j * (∑ i : Fin (2*a+2), C (deriv γ s₀ i) * X ^ (i : ℕ)).eval (t j) /
      ((poly a (γ s₀)).eval (t j))^(α+1) = μ
    field_simp
    ring
  have total : HasDerivAt (fun s => transform t c α (poly a (γ s)) (η s))
      (flow t c α (poly a (γ s₀)) (∑ i : Fin (2*a+2), C (deriv γ s₀ i) * X ^ (i : ℕ)) (η s₀) +
        slope t c α (poly a (γ s₀)) (η s₀) * η') s₀ := by
    refine (HasDerivAt.fun_sum fun j _ => term j).congr_deriv ?_
    rw [sum_add_distrib,← mul_sum,← sum_mul]
    rfl
  have eq := total.unique ((hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq zero)
  have key := tangent_flow mem tan one off
  rw [zero.self_of_nhds,mul_zero,zero_add] at key
  linear_combination (poly a (γ s₀)).eval (η s₀) * eq - key

/-- At a real zero u, off the nodes, of the Cauchy transform of the weights of a
polynomial Q with the first 2a+1 rows, the sum of the weights times F(t j)/(t j - u)
vanishes for every real polynomial F of degree at most 2a+1. -/
theorem zero_test (rows : ∀ m < 2*a+1, ∑ j, c j * t j ^ m / (Q.eval (t j))^α = 0) {u : ℝ}
    (off : ∀ j, t j ≠ u) (zero : transform t c α Q u = 0) {F : ℝ[X]}
    (deg : F.natDegree < 2*a+2) :
    ∑ j, c j / Q.eval (t j) ^ α * F.eval (t j) / (t j - u) = 0 := by
  let G := F /ₘ (X - C u)
  have dG : G.natDegree < 2*a+1 := by
    change (F /ₘ (X - C u)).natDegree < _
    rw [natDegree_divByMonic _ (monic_X_sub_C u),natDegree_X_sub_C]
    omega
  have low : ∑ j, c j / Q.eval (t j) ^ α * G.eval (t j) = 0 := by
    rw [sum_eval t _ G dG]
    refine sum_eq_zero fun i hi => ?_
    have row : ∑ j, c j / Q.eval (t j) ^ α * t j ^ i = 0 := by
      rw [← rows i (mem_range.mp hi)]
      exact sum_congr rfl fun j _ => by ring
    rw [row,mul_zero]
  have term (j : Fin n) : c j / Q.eval (t j) ^ α * F.eval (t j) / (t j - u) =
      F.eval u * (c j / Q.eval (t j) ^ α / (t j - u)) +
        c j / Q.eval (t j) ^ α * G.eval (t j) := by
    have gap := sub_ne_zero.mpr (off j)
    have eF : F.eval (t j) = F.eval u + (t j - u) * G.eval (t j) := eval_split F u (t j)
    rw [eF]
    generalize c j / Q.eval (t j) ^ α = ν
    field_simp
  rw [sum_congr rfl fun j _ => term j,sum_add_distrib,← mul_sum,low,add_zero]
  change F.eval u * transform t c α Q u = 0
  rw [zero,mul_zero]

/-- At a real zero u, off the nodes, of the Cauchy transform of the weights of a
polynomial Q with the first 2a+1 rows, F(u) times the slope of the Cauchy transform is the
sum of the weights times F(t j)/(t j - u)^2, for every real polynomial F of degree at most
2a+2. -/
theorem slope_test (rows : ∀ m < 2*a+1, ∑ j, c j * t j ^ m / (Q.eval (t j))^α = 0) {u : ℝ}
    (off : ∀ j, t j ≠ u) (zero : transform t c α Q u = 0) {F : ℝ[X]}
    (deg : F.natDegree < 2*a+3) :
    F.eval u * slope t c α Q u = ∑ j, c j / Q.eval (t j) ^ α * F.eval (t j) / (t j - u)^2 := by
  let G := F /ₘ (X - C u)
  let H := G /ₘ (X - C u)
  have dH : H.natDegree < 2*a+1 := by
    change ((F /ₘ (X - C u)) /ₘ (X - C u)).natDegree < _
    rw [natDegree_divByMonic _ (monic_X_sub_C u),natDegree_divByMonic _ (monic_X_sub_C u),
      natDegree_X_sub_C]
    omega
  have low : ∑ j, c j / Q.eval (t j) ^ α * H.eval (t j) = 0 := by
    rw [sum_eval t _ H dH]
    refine sum_eq_zero fun i hi => ?_
    have row : ∑ j, c j / Q.eval (t j) ^ α * t j ^ i = 0 := by
      rw [← rows i (mem_range.mp hi)]
      exact sum_congr rfl fun j _ => by ring
    rw [row,mul_zero]
  have term (j : Fin n) : c j / Q.eval (t j) ^ α * F.eval (t j) / (t j - u)^2 =
      F.eval u * (c j / Q.eval (t j) ^ α / (t j - u)^2) +
        G.eval u * (c j / Q.eval (t j) ^ α / (t j - u)) +
        c j / Q.eval (t j) ^ α * H.eval (t j) := by
    have gap := sub_ne_zero.mpr (off j)
    have eF : F.eval (t j) = F.eval u + (t j - u) * G.eval (t j) := eval_split F u (t j)
    have eG : G.eval (t j) = G.eval u + (t j - u) * H.eval (t j) := eval_split G u (t j)
    rw [eF,eG]
    generalize c j / Q.eval (t j) ^ α = ν
    field_simp
    ring
  rw [sum_congr rfl fun j _ => term j,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,low,
    add_zero]
  change _ = F.eval u * slope t c α Q u + G.eval u * transform t c α Q u
  rw [zero,mul_zero,add_zero]

/-- At a real zero u, off the nodes, of the Cauchy transform of the weights of a
polynomial Q that is positive at the nodes and has the first 2a+1 rows, F(u) times the
slope of the Cauchy transform is positive, for every real polynomial F of degree at most
2a+2 with c j F(t j) > 0 at every node, when there is at least one node. -/
theorem slope_pos (rows : ∀ m < 2*a+1, ∑ j, c j * t j ^ m / (Q.eval (t j))^α = 0)
    (pos : ∀ j, 0 < Q.eval (t j)) {u : ℝ} (off : ∀ j, t j ≠ u)
    (zero : transform t c α Q u = 0) {F : ℝ[X]} (deg : F.natDegree < 2*a+3)
    (sign : ∀ j, 0 < c j * F.eval (t j)) (some : 0 < n) :
    0 < F.eval u * slope t c α Q u := by
  rw [slope_test rows off zero deg]
  refine sum_pos (fun j _ => div_pos ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr (off j))))
    ⟨⟨0,some⟩,mem_univ _⟩
  rw [div_mul_eq_mul_div]
  exact div_pos (sign j) (Real.rpow_pos_of_pos (pos j) α)

/-- Direction of a real zero of the Cauchy transform. Under the hypotheses of `root_speed`,
if F is a real polynomial of degree at most 2a+2 with c j F(t j) > 0 at every node, then
the derivative η' of the zero at s₀ has the sign of F(η s₀). -/
theorem root_direction {η : ℝ → ℝ} {η' : ℝ}
    (lvl : ∀ᶠ s in 𝓝 s₀, poly a (γ s) ∈ level t c α a s) (diff : DifferentiableAt ℝ γ s₀)
    (dη : HasDerivAt η η' s₀) (off : ∀ j, t j ≠ η s₀)
    (zero : ∀ᶠ s in 𝓝 s₀, transform t c α (poly a (γ s)) (η s) = 0) {F : ℝ[X]}
    (deg : F.natDegree < 2*a+3) (sign : ∀ j, 0 < c j * F.eval (t j)) :
    0 < η' * F.eval (η s₀) := by
  have speed := root_speed lvl diff dη off zero
  have mem := lvl.self_of_nhds.1
  have some : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp [slope] at speed
    · exact pos
  have up := slope_pos mem.2.2.2 (fun j => mem.2.2.1 (t j)) off zero.self_of_nhds deg sign some
  have ne : slope t c α (poly a (γ s₀)) (η s₀) ≠ 0 := by
    intro eq
    rw [eq,mul_zero,zero_mul] at speed
    exact zero_ne_one speed
  have scale : 0 < slope t c α (poly a (γ s₀)) (η s₀)^2 * (poly a (γ s₀)).eval (η s₀) :=
    mul_pos (sq_pos_of_ne_zero ne) (mem.2.2.1 (η s₀))
  refine (mul_pos_iff_of_pos_right scale).mp ?_
  have eq : η' * F.eval (η s₀) *
      (slope t c α (poly a (γ s₀)) (η s₀)^2 * (poly a (γ s₀)).eval (η s₀)) =
      η' * slope t c α (poly a (γ s₀)) (η s₀) * (poly a (γ s₀)).eval (η s₀) *
        (F.eval (η s₀) * slope t c α (poly a (γ s₀)) (η s₀)) := by
    ring
  rw [eq,speed,one_mul]
  exact up

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
