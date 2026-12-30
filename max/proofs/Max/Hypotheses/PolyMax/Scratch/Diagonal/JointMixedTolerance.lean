import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedJacobian

/-! # A common relative tolerance for the force and determinant

The field scale is nearest distance times unsigned slope. The
determinant scale is the cube of that same slope. At L bits one
anchored polynomial of degree linear in L works at every strength
vector, with a factor of 1024 between the inner and outer tests.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTolerance

open Electrostatics Conditioned Packing.Charts JointMixedJacobian

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {c : Chart Space} {P : Polynomial ℝ} {τ ε : ℝ}

def near [NeZero n] (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) :=
  {x ∈ smallField p q τ | |(fderiv ℝ (field p q) x).det| < τ * Conditioned.slope p q x ^ 3}

def score (τ r s : ℝ) (v : Space) (b : ℝ) :=
  (τ/16 * r * s^3)^2 - (‖v‖ * s^2)^2 - (r * b)^2

private theorem accept {r s b : ℝ} {v : Space} (ht : 0 < τ) (hr : 0 < r) (hs : 0 < s)
    (low : ‖v‖ ≤ τ/32 * r * s) (small : |b| ≤ τ/32 * s^3) :
    0 < score τ r s v b := by
  have vf : ‖v‖ * s^2 ≤ τ/32 * r * s^3 :=
    (mul_le_mul_of_nonneg_right low (sq_nonneg s)).trans_eq (by ring)
  have jb : |r * b| ≤ τ/32 * r * s^3 := by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left small hr.le).trans_eq (by ring)
  have a := pow_le_pow_left₀ (by positivity) vf 2
  have d := pow_le_pow_left₀ (abs_nonneg _) jb 2
  rw [sq_abs] at d
  unfold score
  linarith only [a,d,show 0 < (τ/32 * r * s^3)^2 by positivity]

private theorem detect {r s b : ℝ} {v : Space} (ht : 0 < τ) (hr : 0 < r) (hs : 0 < s)
    (pass : 0 < score τ r s v b) :
    ‖v‖ < τ/16 * r * s ∧ |b| < τ/16 * s^3 := by
  unfold score at pass
  have vf : ‖v‖ * s^2 < τ/16 * r * s^3 := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    linarith only [pass,sq_nonneg (r*b)]
  have jb : |r * b| < τ/16 * r * s^3 := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [sq_abs]
    linarith only [pass,sq_nonneg (‖v‖*s^2)]
  rw [abs_mul,abs_of_pos hr] at jb
  exact ⟨lt_of_mul_lt_mul_right (vf.trans_eq (by ring)) (sq_nonneg s),
    lt_of_mul_lt_mul_left (jb.trans_eq (by ring)) hr.le⟩

def value (c : Chart Space) (P : Polynomial ℝ) (p : Fin n → Space)
    (q : Fin n → ℝ) (τ : ℝ) (x : Space) :=
  score τ (dist x c.center) (unsigned c P p q x) (vector c P p q x) (matrixAt c P p q x).det

structure Fit (τ : ℝ) (P : Polynomial ℝ) : Prop where
  pos : 0 < τ
  fine : ∃ ε : ℝ, Accurate P ε ∧ 84*ε ≤ 1 ∧ 2^32*ε ≤ τ

theorem approx (L : ℕ) : ∃ P : Polynomial ℝ, P.natDegree ≤ 77 * (L+55) ∧
    Fit ((2:ℝ)^L)⁻¹ P := by
  obtain ⟨P,deg,h⟩ := approximate_anchored_degree (L+32)
  let ε := ((2:ℝ)^(L+32))⁻¹
  have eq : 2^32*ε = ((2:ℝ)^L)⁻¹ := by
    unfold ε
    rw [pow_add]
    field_simp
  have le : ((2:ℝ)^L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  exact ⟨P,deg,by positivity,ε,⟨by unfold ε; positivity,by linarith,h⟩,by linarith,eq.le⟩

theorem comparison [NeZero n] (h : Fit τ P) (g : Domain p c x)
    (ctr : ∃ i, p i = c.center) (close : ∀ i, dist x c.center ≤ 2 * dist x (p i))
    (active : ∃ i, q i ≠ 0) :
    (x ∈ near p q (τ/1024) → 0 < value c P p q τ x) ∧
    (0 < value c P p q τ x → x ∈ near p q τ) := by
  obtain ⟨ht,ε,acc,small,fine⟩ := h
  let r := dist x c.center
  let s := Conditioned.slope p q x
  let w := unsigned c P p q x
  let v := vector c P p q x
  let a := (matrixAt c P p q x).det
  let b := (fderiv ℝ (field p q) x).det
  have hr : 0 < r := g.radial
  have hs : 0 < s := slope_pos active g.away
  have bounds : s ≤ 2*w ∧ w ≤ 2*s := JointMixedJacobian.size acc g q
  have hw : 0 < w := by linarith [bounds.1]
  have lo : scale p q x ≤ r*s := by
    obtain ⟨i,hi⟩ := ctr
    rw [scale_eq]
    exact mul_le_mul_of_nonneg_right ((Finset.inf'_le _ (Finset.mem_univ i)).trans_eq
      (congrArg (dist x) hi)) hs.le
  have hi : r*s ≤ 2 * scale p q x := by
    obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => dist x (p i)
    rw [scale_eq,e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (close i) hs.le
  have ev : ‖v - field p q x‖ ≤ τ/1024 * (r*s) :=
    (acc.vector g q).trans (mul_le_mul_of_nonneg_right (by linarith [acc.nonneg]) (by positivity))
  have eb : |a-b| ≤ τ/1024 * s^3 :=
    (determinant acc small g q).trans
      (mul_le_mul_of_nonneg_right (by linarith [acc.nonneg]) (by positivity))
  constructor
  · rintro ⟨⟨_,low⟩,det⟩
    apply accept ht hr hw
    · change ‖v‖ ≤ τ/32 * r * w
      linarith only [norm_sub_norm_le v (field p q x),ev,low,
        mul_le_mul_of_nonneg_left lo ht.le,
        mul_le_mul_of_nonneg_left bounds.1 (mul_pos ht hr).le,show 0 < τ*r*w by positivity]
    change |a| ≤ τ/32 * w^3
    change |b| < τ/1024 * s^3 at det
    linarith only [abs_sub_abs_le_abs_sub a b,eb,det,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le bounds.1 3) ht.le,
      show 0 < τ*w^3 by positivity]
  intro pass
  obtain ⟨vf,jb⟩ := detect ht hr hw (show 0 < score τ r w v a from pass)
  refine ⟨⟨g.away,?_⟩,?_⟩
  · have err := norm_sub_norm_le (field p q x) v
    rw [norm_sub_rev] at err
    linarith only [err,vf,ev,mul_le_mul_of_nonneg_left hi ht.le,
      mul_le_mul_of_nonneg_left bounds.2 (mul_pos ht hr).le,show 0 < τ*r*s by positivity]
  change |b| < τ*s^3
  have err := abs_sub_abs_le_abs_sub b a
  rw [abs_sub_comm] at err
  linarith only [err,jb,eb,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le bounds.2 3) ht.le,
    show 0 < τ*s^3 by positivity]

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTolerance
