import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCost

/-! # Coordinate moments with one extra reciprocal parameter

For a point in a narrow cone, the three coordinates will be its
normalized axial parameter and two transverse coordinates rescaled
by its axial parameter. One extra generator represents the reciprocal
axial parameter. The bounds below hold for an arbitrary extra generator,
before imposing the Laurent relation. Multipliers on ordinary boxes
pull back along any three multipliers of norm at most one.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentCost

open BranchFlatMoment BranchFlatCost Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v w : ι → Space} {z u f g : ι → ℝ}
  {A B M : ℝ}

/-- Test every ordinary monomial after every power of the extra parameter. -/
def Test (v : ι → Space) (z u : ι → ℝ) (M : ℝ) :=
  ∀ k : ℕ, Profile v (fun i => u i * z i^k) M

theorem Test.base (t : Test v z u M) : Profile v u M := by
  simpa only [pow_zero,mul_one] using t 0

theorem bounded (box : UnitBox v) (small : ∀ i, |z i| ≤ 1) (u : ι → ℝ) :
    Test v z u (∑ i, |u i|) := by
  intro k d
  refine (BranchFlatMoment.bounded box _ d).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (small i))

structure Multiplier (v : ι → Space) (z f : ι → ℝ) (A : ℝ) : Prop where
  pos : 0 ≤ A
  control : ∀ {u : ι → ℝ} {M : ℝ}, 0 ≤ M → Test v z u M →
    Test v z (fun i => u i * f i) (A*M)

theorem lift (h : Cost v f A) (z : ι → ℝ) : Multiplier v z f A := by
  refine ⟨h.pos,?_⟩
  intro u M hm t k
  simpa only [mul_right_comm _ (z _ ^ k)] using h.control hm (t k)

theorem extra (v : ι → Space) (z : ι → ℝ) : Multiplier v z z 1 := by
  refine ⟨zero_le_one,?_⟩
  intro u M _ t k
  simpa only [one_mul,pow_succ',mul_assoc] using t (k+1)

theorem literal (v : ι → Space) (z : ι → ℝ) (a : ℝ) :
    Multiplier v z (fun _ => a) |a| := lift (constant a v) z

theorem axis (v : ι → Space) (z : ι → ℝ) (j : Fin 3) :
    Multiplier v z (fun i => v i j) 1 := lift (coord v j) z

theorem Multiplier.mono (h : Multiplier v z f A) (le : A ≤ B) : Multiplier v z f B :=
  ⟨h.pos.trans le,fun hm hM k d =>
    (h.control hm hM k d).trans (mul_le_mul_of_nonneg_right le hm)⟩

theorem Multiplier.congr (h : Multiplier v z f A) (eq : ∀ i, f i = g i) : Multiplier v z g A :=
  (funext eq : f = g) ▸ h

theorem Multiplier.add (h : Multiplier v z f A) (l : Multiplier v z g B) :
    Multiplier v z (fun i => f i + g i) (A+B) := by
  refine ⟨add_nonneg h.pos l.pos,?_⟩
  intro u M hm t k d
  simp only [moment,mul_add,add_mul,sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (h.control hm t k d) (l.control hm t k d))

theorem Multiplier.mul (h : Multiplier v z f A) (l : Multiplier v z g B) :
    Multiplier v z (fun i => f i * g i) (A*B) := by
  refine ⟨mul_nonneg h.pos l.pos,?_⟩
  intro u M hm t
  simpa only [mul_assoc,mul_left_comm B A] using
    l.control (mul_nonneg h.pos hm) (h.control hm t)

theorem Multiplier.scale (h : Multiplier v z f A) (a : ℝ) :
    Multiplier v z (fun i => a * f i) (|a| * A) := (literal v z a).mul h

theorem Multiplier.neg (h : Multiplier v z f A) : Multiplier v z (fun i => -f i) A := by
  simpa using h.scale (-1)

theorem Multiplier.sub (h : Multiplier v z f A) (l : Multiplier v z g B) :
    Multiplier v z (fun i => f i - g i) (A+B) := by simpa only [sub_eq_add_neg] using h.add l.neg

theorem Multiplier.pow (h : Multiplier v z f A) (d : ℕ) :
    Multiplier v z (fun i => f i ^ d) (A^d) := by
  induction d with
  | zero => simpa using literal v z 1
  | succ d ih => simpa only [pow_succ] using ih.mul h

theorem collect {J : Type} [Fintype J] {w : J → ι → ℝ} {p : J → ℝ}
    (h : ∀ j, Multiplier v z (w j) (p j)) :
    Multiplier v z (fun i => ∑ j, w j i) (∑ j, p j) := by
  refine ⟨sum_nonneg (fun j _ => (h j).pos),?_⟩
  intro u M hm t k d
  simp only [moment,mul_sum,sum_mul]
  rw [sum_comm]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (h j).control hm t k d)

theorem pull (small : ∀ j, Multiplier v z (fun i => w i j) 1) (h : Cost w f A) :
    Multiplier v z f A := by
  have mono (e : Index) : Multiplier v z (fun i => mon e (w i)) 1 := by
    simpa only [mon,Fin.prod_univ_three,one_pow,one_mul] using
      (((small 0).pow (e 0)).mul ((small 1).pow (e 1))).mul ((small 2).pow (e 2))
  refine ⟨h.pos,?_⟩
  intro u M hm t k d
  let b (i : ι) := u i * z i^k * mon d (v i)
  have test : Profile w b M := by
    intro e
    apply le_trans _ (((mono e).control hm t k d).trans_eq (one_mul M))
    apply le_of_eq
    congr 1
    exact sum_congr rfl fun i _ => by unfold b; ring
  apply le_trans _ (h.control hm test 0)
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun i _ => by rw [mon_zero]; unfold b; ring

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightLaurentCost
