import Max.Remeshing.RemeshingProjectionCycle
import Max.Arithmetic.ExclusionCompleteness

/-! # Reachable jump kernels and radial control of arbitrary phase switching

An excursion uses its full registered targets and returns to the common center chart.
Its assigned *kernel* is the physical subspace fixed by that phase, not its target.
The excursion displacement must be bounded by decrease in distance to that kernel.
The switching theorem applies only after this geometric premise has been established.
-/

namespace Max.WhitneyJumpKernelTransport

open Max.RemeshingProjectionCycle
set_option autoImplicit false
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def gap (P : Projection H) (x : H) := ‖x - P x‖

theorem gap_lipschitz (P : Projection H) (x y : H) : gap P y ≤ gap P x + ‖y-x‖ := by
  have e : y-P y=(x-P x)+((y-x)-P (y-x)) := by
    rw [show P (y-x)=P y-P x from P.toLinearMap.map_sub y x]
    abel
  have r : ‖(y-x)-P (y-x)‖ ≤ ‖y-x‖ := by
    have h := P.pythagoras (y-x)
    nlinarith [sq_nonneg ‖P (y-x)‖,norm_nonneg (y-x),norm_nonneg ((y-x)-P (y-x))]
  unfold gap
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- Single-path contracts. Projection preservation and the radial estimate are
required for the reached state at each excursion, with no claims on unreachable states. -/
structure Excursions (x : ℕ → H) (s : ℕ → I) (P : I → Projection H)
    (G : Projection H) (n : ℕ) (A : ℝ) : Prop where
  nonexpanding : ∀ j < n, ‖x (j+1)‖ ≤ ‖x j‖
  kernel_preserved : ∀ j < n, P (s j) (x (j+1)) = P (s j) (x j)
  common_preserved : ∀ j < n, G (x (j+1)) = G (x j)
  radial : ∀ j < n, ‖x (j+1)-x j‖ ≤ A*(gap (P (s j)) (x j)-gap (P (s j)) (x (j+1)))

private theorem bounded_mono {f : ℕ → ℝ} {n : ℕ} (h : ∀ j < n, f (j+1) ≤ f j)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : f j ≤ f i := by
  induction j with
  | zero =>
    have hzero : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · simp [eq]
    · exact (h j (by omega)).trans (ih (by omega) (by omega))

private theorem gap_drop (P : Projection H) (x y : H) (h : P x=P y) :
    gap P x^2 - gap P y^2 = ‖x‖^2-‖y‖^2 := by
  have hx := P.pythagoras x
  have hy := P.pythagoras y
  rw [h] at hx
  unfold gap
  rw [h]
  linarith

/-- A reachable pairwise angle test, applied to the same current state and
only to prior/current near labels. It is weaker than an all-ambient angle bound. -/
def NearAngles (x : ℕ → H) (s : ℕ → I) (P : I → Projection H) (G : Projection H)
    (n : ℕ) (κ τ : ℝ) : Prop :=
  ∀ i j, i < j → j < n → s i ≠ s j →
    gap (P (s i)) (x i) ≤ τ → gap (P (s j)) (x j) ≤ τ →
    gap G (x j) ≤ κ*(gap (P (s i)) (x j)+gap (P (s j)) (x j))

/-- When two physical projectors multiply to the common projector, their
linear-regularity constant is one. The eighth center-fan direction is included. -/
theorem angle_of_product (P Q G : Projection H) (product : ∀ z, P (Q z)=G z) (x : H) :
    gap G x ≤ gap P x+gap Q x := by
  have h : x-G x=(x-P x)+P (x-Q x) := by
    rw [show P (x-Q x)=P x-P (Q x) from P.toLinearMap.map_sub _ _,product]
    abel
  have contraction : ‖P (x-Q x)‖ ≤ ‖x-Q x‖ := by
    nlinarith [P.sq_contraction (x-Q x),norm_nonneg (x-Q x),norm_nonneg (P (x-Q x))]
  unfold gap
  rw [h]
  exact (norm_add_le _ _).trans (by linarith)

theorem near_angles_of_products (x : ℕ → H) (s : ℕ → I) (P : I → Projection H)
    (G : Projection H) (n : ℕ) (τ : ℝ)
    (products : ∀ i j, i≠j → ∀ z, P i (P j z)=G z) : NearAngles x s P G n 1 τ := by
  intro i j _ _ ne _ _
  simpa only [one_mul] using angle_of_product _ _ _ (products _ _ ne) (x j)

private theorem positive_budget (x : ℕ → H) (s : ℕ → I) (P : I → Projection H)
    (G : Projection H) (n : ℕ) (A κ τ : ℝ) (hA : 0 ≤ A) (hκ : 0 ≤ κ) (ht : 0 < τ)
    (run : Excursions x s P G n A) (angle : NearAngles x s P G n κ τ)
    (budget : ‖x 0‖^2-‖x n‖^2 ≤ τ^2) :
    ‖x n-x 0‖ ≤ max (A^2+2*A) (2*Real.sqrt (1+κ^2*(A+2)^2))*τ := by
  let F := fun j => A*(‖x 0‖^2-‖x j‖^2)/τ
  let d := fun j => ‖x j-x 0‖
  have dec {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : ‖x j‖^2 ≤ ‖x i‖^2 := by
    have h := bounded_mono (f:=fun k => ‖x k‖) run.nonexpanding ij jn
    nlinarith [norm_nonneg (x i),norm_nonneg (x j)]
  have fmono {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : F i ≤ F j :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [dec ij jn]) hA) ht.le
  have fbound {i : ℕ} (hi : i ≤ n) : F i ≤ A*τ := by
    apply (div_le_iff₀ ht).2
    have hb := mul_le_mul_of_nonneg_left (show ‖x 0‖^2-‖x i‖^2 ≤ τ^2 by
      linarith [dec hi le_rfl]) hA
    nlinarith only [hb]
  have common {k : ℕ} (hk : k ≤ n) : G (x k) = G (x 0) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (run.common_preserved k (by omega)).trans (ih (by omega))
  let History := fun j =>
    d j ≤ F j ∨
    (∃ i, i < j ∧ gap (P (s i)) (x i) ≤ τ ∧ gap (P (s i)) (x j) ≤ τ+F j ∧
      d j + A*gap (P (s i)) (x j) ≤ A*τ+(A+1)*F j) ∨
    (∃ i, i ≤ j ∧ gap G (x i) ≤ κ*(A+2)*τ)
  have hist : ∀ j ≤ n, History j := by
    intro j
    induction j with
    | zero => intro _; exact Or.inl (by simp [F,d])
    | succ j ih =>
      intro hsucc
      have hj : j < n := by omega
      have hhist := ih (by omega)
      have fstep := fmono (i:=j) (j:=j+1) (by omega) hsucc
      have f0 : 0 ≤ F j := by simpa [F] using fmono (i:=0) (j:=j) (Nat.zero_le j) (by omega)
      let a := gap (P (s j)) (x j)
      let b := gap (P (s j)) (x (j+1))
      let l := ‖x (j+1)-x j‖
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      have he : a^2-b^2=‖x j‖^2-‖x (j+1)‖^2 :=
        gap_drop _ _ _ (run.kernel_preserved j hj).symm
      have hba : b ≤ a := by nlinarith [dec (i:=j) (j:=j+1) (by omega) hsucc]
      have hr : l ≤ A*(a-b) := run.radial j hj
      have dl : d (j+1) ≤ d j+l := by
        have h := norm_sub_le_norm_sub_add_norm_sub (x (j+1)) (x j) (x 0)
        dsimp [d,l]; linarith
      have far_cost (far : ¬a ≤ τ) : l ≤ F (j+1)-F j := by
        have z := mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ a+b-τ by linarith only [far,hb])
        have m := mul_le_mul_of_nonneg_left (show (a-b)*τ ≤ a^2-b^2 by nlinarith only [z]) hA
        have hz : l*τ ≤ A*(a^2-b^2) := by
          nlinarith only [mul_le_mul_of_nonneg_right hr ht.le,m]
        dsimp [F]
        rw [← sub_div, le_div_iff₀ ht]
        rw [he] at hz
        linarith
      rcases hhist with no|⟨i,hi,oldNear,oldDist,pot⟩|⟨k,hk,hg⟩
      · by_cases near : a ≤ τ
        · apply Or.inr; apply Or.inl
          refine ⟨j,by omega,near,?_,?_⟩
          · change b ≤ τ+F (j+1)
            linarith
          · change d (j+1)+A*b ≤ _
            have hp := mul_le_mul_of_nonneg_left near hA
            nlinarith [mul_nonneg hA f0]
        · have fl := far_cost near
          exact Or.inl (by linarith)
      · by_cases near : a ≤ τ
        · by_cases same : s i = s j
          · apply Or.inr; apply Or.inl
            refine ⟨i,by omega,oldNear,?_,?_⟩
            · rw [same] at oldDist ⊢
              change a ≤ _ at oldDist; change b ≤ _
              linarith
            · rw [same] at pot ⊢
              change d j + A*a ≤ _ at pot
              change d (j+1) + A*b ≤ _
              have ff := mul_le_mul_of_nonneg_left fstep (by linarith : 0 ≤ A+1)
              nlinarith
          · apply Or.inr; apply Or.inr
            refine ⟨j,by omega,?_⟩
            have hpair := angle i j hi hj same oldNear near
            have z := mul_le_mul_of_nonneg_left (show gap (P (s i)) (x j)+a ≤ (A+2)*τ by
              nlinarith [fbound (i:=j) (by omega)]) hκ
            nlinarith only [hpair,z]
        · have fl := far_cost near
          have lip : gap (P (s i)) (x (j+1)) ≤ gap (P (s i)) (x j)+l :=
            gap_lipschitz _ _ _
          apply Or.inr; apply Or.inl
          refine ⟨i,by omega,oldNear,by linarith,?_⟩
          have mf := mul_le_mul_of_nonneg_left fl (by linarith : 0 ≤ A+1)
          have ml := mul_le_mul_of_nonneg_left lip hA
          nlinarith
      · exact Or.inr (Or.inr ⟨k,by omega,hg⟩)
  have small : d n ≤ (A^2+2*A)*τ →
      d n ≤ max (A^2+2*A) (2*Real.sqrt (1+κ^2*(A+2)^2))*τ := fun h =>
    h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) ht.le)
  rcases hist n le_rfl with short|⟨i,_,_,_,pot⟩|⟨i,hi,near⟩
  · apply small
    have z := mul_nonneg (show 0 ≤ A^2+A by positivity) ht.le
    nlinarith [fbound (i:=n) le_rfl]
  · apply small
    have gz : 0 ≤ gap (P (s i)) (x n) := norm_nonneg _
    have f := mul_le_mul_of_nonneg_left (fbound (i:=n) le_rfl) (show 0 ≤ A+1 by linarith)
    nlinarith [mul_nonneg hA gz]
  · let C := Real.sqrt (1+κ^2*(A+2)^2)
    have hc : C^2=1+κ^2*(A+2)^2 := Real.sq_sqrt (by positivity)
    have gn : gap G (x n) ≤ gap G (x 0) := by
      have g := gap_drop G (x 0) (x n) (common le_rfl).symm
      nlinarith [dec (i:=0) (j:=n) (Nat.zero_le _) le_rfl,
        show 0 ≤ gap G (x n) from norm_nonneg _,show 0 ≤ gap G (x 0) from norm_nonneg _]
    have gz : gap G (x 0) ≤ C*τ := by
      have g := gap_drop G (x 0) (x i) (common hi).symm
      have r := sq_le_sq' (show -(κ*(A+2)*τ) ≤ gap G (x i) by
        have : 0 ≤ gap G (x i) := norm_nonneg _; linarith) near
      have h := dec hi le_rfl
      have hcT : (C*τ)^2=(1+κ^2*(A+2)^2)*τ^2 := by rw [mul_pow,hc]
      nlinarith [show 0 ≤ gap G (x 0) from norm_nonneg _,
        show 0 ≤ C*τ from mul_nonneg (Real.sqrt_nonneg _) ht.le]
    have endpoint : ‖x n-x 0‖ ≤ gap G (x n)+gap G (x 0) := by
      have h := norm_sub_le_norm_sub_add_norm_sub (x n) (G (x n)) (x 0)
      rw [norm_sub_rev (G (x n)), common le_rfl] at h
      simpa [gap,common le_rfl] using h
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) ht.le)
    change ‖x n-x 0‖ ≤ (2*C)*τ
    linarith

/-- The near/far excursion theorem has no dependence on word length, phase count,
total travel, minimum dwell, or the number of kernel labels. -/
theorem arbitrary_switch (x : ℕ → H) (s : ℕ → I) (P : I → Projection H)
    (G : Projection H) (n : ℕ) (A κ : ℝ) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (run : Excursions x s P G n A)
    (angle : NearAngles x s P G n κ (Real.sqrt (‖x 0‖^2-‖x n‖^2))) :
    ‖x n-x 0‖ ≤ max (A^2+2*A) (2*Real.sqrt (1+κ^2*(A+2)^2))*
      Real.sqrt (‖x 0‖^2-‖x n‖^2) := by
  have mn {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : ‖x j‖ ≤ ‖x i‖ :=
    bounded_mono (f:=fun k => ‖x k‖) run.nonexpanding ij jn
  have drop : 0 ≤ ‖x 0‖^2-‖x n‖^2 := by
    nlinarith [mn (Nat.zero_le n) le_rfl,norm_nonneg (x n)]
  by_cases hz : ‖x 0‖^2-‖x n‖^2=0
  · have same : ∀ j ≤ n, x j=x 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have h0 := mn (Nat.zero_le j) (j:=j) (by omega)
        have h1 := mn (i:=j) (j:=j+1) (by omega) hj
        have h2 := mn (i:=j+1) (j:=n) hj le_rfl
        have equal : ‖x j‖=‖x (j+1)‖ := by
          nlinarith [norm_nonneg (x n),norm_nonneg (x 0)]
        have gd := gap_drop (P (s j)) (x j) (x (j+1)) (run.kernel_preserved j (by omega)).symm
        rw [equal,sub_self] at gd
        have eqg : gap (P (s j)) (x j)=gap (P (s j)) (x (j+1)) := by
          nlinarith [show 0 ≤ gap (P (s j)) (x j) from norm_nonneg _,
            show 0 ≤ gap (P (s j)) (x (j+1)) from norm_nonneg _]
        have hr := run.radial j (by omega)
        rw [eqg,sub_self,mul_zero] at hr
        exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hr (norm_nonneg _)))).trans (ih (by omega))
    rw [hz,Real.sqrt_zero,mul_zero,same n le_rfl,sub_self,norm_zero]
  · exact positive_budget x s P G n A κ _ hA hκ (Real.sqrt_pos.2 (lt_of_le_of_ne drop (Ne.symm hz)))
      run angle (Real.sq_sqrt drop).ge

open scoped InnerProductSpace

/-- A full target containing the physical kernel preserves its orthogonal component. -/
theorem keeps_component (P Q : Projection H) (fixed : ∀ z, Q (P z)=P z) (x : H) :
    P (Q x)=P x := by
  apply ext_inner_right ℝ
  intro y
  calc ⟪P (Q x),y⟫_ℝ = ⟪Q x,P y⟫_ℝ := P.symmetric _ _
       _ = ⟪x,Q (P y)⟫_ℝ := Q.symmetric _ _
       _ = ⟪P x,y⟫_ℝ := by rw [fixed]; exact (P.symmetric _ _).symm

theorem word_keeps_component (P : Projection H) (w : List (Projection H))
    (fixed : ∀ Q ∈ w, ∀ z, Q (P z)=P z) (x : H) : P (wordMap w x)=P x := by
  induction w generalizing x with
  | nil => rfl
  | cons Q w ih =>
    rw [wordMap_cons,ih (fun T h => fixed T (List.mem_cons_of_mem Q h)),
      keeps_component P Q (fixed Q (List.mem_cons_self ..))]

/-- Scalar loss charges first-order motion of the coefficient chart, including its
zero-complement branch. The identity (a-b)²≥0 removes a factor of traversal length. -/
theorem coercive_radial {a b c t : ℝ} (ha : 0 ≤ a) (charge : c*t*a^2 ≤ a^2-b^2) : c*t*a ≤ 2*(a-b) := by
  rcases eq_or_lt_of_le ha with h|h
  · rw [← h] at charge ⊢
    nlinarith
  · apply (mul_le_mul_iff_left₀ h).mp
    nlinarith only [charge,sq_nonneg (a-b)]

/-- Same-chart reconstruction at the two ends converts this coefficient estimate
into the radial excursion premise without a subdivision or variation factor. -/
theorem coefficient_phase {B : Type*} [NormedAddCommGroup B] (β : ℕ → B)
    (a t : ℕ → ℝ) (n : ℕ) (K c : ℝ) (hK : 0 ≤ K) (hc : 0<c)
    (radius : ∀ j ≤ n, 0 ≤ a j)
    (charge : ∀ j < n, c*t j*(a j)^2 ≤ (a j)^2-(a (j+1))^2)
    (change : ∀ j < n, ‖β (j+1)-β j‖ ≤ K*t j*a j) :
    ‖β n-β 0‖ ≤ (2*K/c)*(a 0-a n) := by
  have hprefix : ∀ j ≤ n, c*‖β j-β 0‖ ≤ 2*K*(a 0-a j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have h : j<n := by omega
      have rd := coercive_radial (radius j (by omega)) (charge j h)
      have p := ih (by omega)
      have tri := norm_sub_le_norm_sub_add_norm_sub (β (j+1)) (β j) (β 0)
      have step := mul_le_mul_of_nonneg_left (change j h) hc.le
      have lhs := mul_le_mul_of_nonneg_left tri hc.le
      have rhs := mul_le_mul_of_nonneg_left rd hK
      nlinarith only [p,lhs,step,rhs]
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith [hprefix n le_rfl]

def joined (w : ℕ → List (Projection H)) (n : ℕ) := (List.range n).flatMap w

theorem phase_word (w : ℕ → List (Projection H)) (x : ℕ → H) (n : ℕ)
    (step : ∀ j<n, x (j+1)=wordMap (w j) (x j)) : wordMap (joined w n) (x 0)=x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [joined, List.range_succ, List.flatMap_append, wordMap_append]
    simp only [List.flatMap_singleton]
    rw [← joined, ih (fun j h => step j (by omega)),← step n (by omega)]

/-- Bound one predetermined signed instrument against the **actual total loss**
of all full target projections, with neither inserted center targets nor output memory. -/
theorem signed_word (w : ℕ → List (Projection H)) (x : ℕ → H) (s : ℕ → I)
    (P : I → Projection H) (G : Projection H) (n : ℕ) (A κ : ℝ)
    (hA : 0 ≤ A) (hκ : 0 ≤ κ) (g : H →L[ℝ] ℝ)
    (step : ∀ j<n, x (j+1)=wordMap (w j) (x j))
    (contains : ∀ j<n, ∀ T ∈ w j, ∀ z, T (P (s j) z)=P (s j) z)
    (global : ∀ j<n, ∀ T ∈ w j, ∀ z, T (G z)=G z)
    (radial : ∀ j<n, ‖x (j+1)-x j‖ ≤ A*(gap (P (s j)) (x j)-gap (P (s j)) (x (j+1))))
    (angle : NearAngles x s P G n κ (Real.sqrt (2*loss (joined w n) (x 0)))) :
    |g (x n)-g (x 0)| ≤ ‖g‖*(max (A^2+2*A) (2*Real.sqrt (1+κ^2*(A+2)^2))*
      Real.sqrt (2*loss (joined w n) (x 0))) := by
  have he := word_loss (joined w n) (x 0)
  rw [phase_word w x n step] at he
  rw [he] at angle ⊢
  have run : Excursions x s P G n A := {
    nonexpanding := fun j hj => by rw [step j hj]; exact wordMap_contraction _ _
    kernel_preserved := fun j hj => by rw [step j hj]; exact word_keeps_component _ _ (contains j hj) _
    common_preserved := fun j hj => by rw [step j hj]; exact word_keeps_component _ _ (global j hj) _
    radial := radial }
  have h := g.le_opNorm (x n-x 0)
  rw [map_sub,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (arbitrary_switch x s P G n A κ hA hκ run angle)
    (norm_nonneg _))

/-- A reducing physical subspace can hide arbitrarily bad ambient angles. Its
own projection residuals never exceed the corresponding actual word residuals. -/
theorem reducing_word (O : Projection H) (w : List (Projection H))
    (commutes : ∀ T ∈ w, ∀ x, O (T x)=T (O x)) (x : H) :
    O (wordMap w x)=wordMap w (O x) ∧ loss w (O x) ≤ loss w x := by
  induction w generalizing x with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons T w ih =>
    have here := commutes T (List.mem_cons_self ..) x
    obtain ⟨endEq,cost⟩ := ih (fun Q h => commutes Q (List.mem_cons_of_mem T h)) (T x)
    have step := O.sq_contraction (x-T x)
    rw [show O (x-T x)=O x-O (T x) from O.toLinearMap.map_sub _ _,here] at step
    rw [here] at endEq cost
    refine ⟨endEq,?_⟩
    change ‖O x-T (O x)‖^2/2+loss w (T (O x)) ≤ ‖x-T x‖^2/2+loss w (T x)
    linarith

/-- A signed read needs the switch premises only on its reducing visible
trajectory. The final multiplier is applied to the registered full-word loss.
An instrument vanishing on the initial hidden mode alone is insufficient. -/
theorem visible_switch (w : List (Projection H)) (O : Projection H)
    (commutes : ∀ T ∈ w, ∀ z, O (T z)=T (O z))
    (g : H →L[ℝ] ℝ) (visible : ∀ z, g (O z)=g z)
    (x : ℕ → H) (s : ℕ → I) (P : I → Projection H) (G : Projection H) (n : ℕ)
    (endpoint : wordMap w (x 0)=x n) (A κ : ℝ) (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (run : Excursions (fun j => O (x j)) s P G n A)
    (angle : NearAngles (fun j => O (x j)) s P G n κ (Real.sqrt (2*loss w (O (x 0))))) :
    |g (x n)-g (x 0)| ≤ ‖g‖*(max (A^2+2*A) (2*Real.sqrt (1+κ^2*(A+2)^2))*
      Real.sqrt (2*loss w (x 0))) := by
  obtain ⟨endEq,cost⟩ := reducing_word O w commutes (x 0)
  rw [endpoint] at endEq
  have he := word_loss w (O (x 0))
  rw [← endEq] at he
  rw [he] at angle
  have bound := arbitrary_switch (fun j => O (x j)) s P G n A κ hA hκ run angle
  rw [← he] at bound
  have cpos : 0 ≤ max (A^2+2*A) (2*Real.sqrt (1+κ^2*(A+2)^2)) :=
    (show 0 ≤ A^2+2*A by positivity).trans (le_max_left ..)
  have h := g.le_opNorm (O (x n)-O (x 0))
  rw [map_sub,visible,visible,Real.norm_eq_abs] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact bound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) cpos)

section Fibers
variable {K X Y V Z J D : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
  [AddCommGroup Z] [Module K Z] [AddCommGroup J] [Module K J] [AddCommGroup D] [Module K D]

/-- The new test is pulled through the actual intervening transport. The old and
new labels alone do not specify this map. -/
def jointRows (seen : X →ₗ[K] Z) (old : X →ₗ[K] J) (next : V →ₗ[K] D)
    (T : X →ₗ[K] V) : X →ₗ[K] Z × (J × D) := seen.prod (old.prod (next.comp T))

theorem joint_kernel (seen : X →ₗ[K] Z) (old : X →ₗ[K] J) (next : V →ₗ[K] D)
    (T : X →ₗ[K] V) :
    LinearMap.ker (jointRows seen old next T) =
      LinearMap.ker seen ⊓ (LinearMap.ker old ⊓ (LinearMap.ker next).comap T) := by
  ext x
  simp [jointRows, LinearMap.mem_ker]

/-- Exact image of a committed affine fiber, including unsurveyed target modes
and noninjective transport. A kernel split cannot supply a new coordinate. -/
theorem reachable_fiber (F : X →ₗ[K] Y) (T : X →ₗ[K] V) (x₀ : X) (v : V) :
    (∃ x, F x=F x₀ ∧ T x=v) ↔ v-T x₀ ∈ (LinearMap.ker F).map T := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x-x₀,by simp [LinearMap.mem_ker,h],map_sub T x x₀⟩
  · rintro ⟨z,hz,he⟩
    have h : F z=0 := hz
    exact ⟨z+x₀,by simp [h],by rw [map_add,he]; abel⟩

/-- Constancy of an arbitrary linear observation over that reachable affine image
is equivalent to an annihilator condition on the *reachable* direction subspace. -/
theorem read_on_fiber (F : X →ₗ[K] Y) (T : X →ₗ[K] V) (r : V →ₗ[K] Z) (x₀ : X) :
    (∀ x, F x=F x₀ → r (T x)=r (T x₀)) ↔
      (LinearMap.ker F).map T ≤ LinearMap.ker r := by
  constructor
  · intro h y hy
    obtain ⟨v,hv,rfl⟩ := hy
    have hv' : F v=0 := hv
    have he := h (v+x₀) (by simp [hv'])
    simpa [LinearMap.mem_ker] using he
  · intro h x hx
    have hz := h ((reachable_fiber F T x₀ (T x)).mp ⟨x,hx,rfl⟩)
    change r (T x-T x₀)=0 at hz
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz

/-- Vanishing average cannot hide any newly forbidden direction if all event
weights are positive and full signed jump values are squared. -/
theorem two_charge_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    (a : H₁) (b : H₂) {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    u*‖a‖^2+v*‖b‖^2=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    have h₁ := mul_nonneg hu.le (sq_nonneg ‖a‖)
    have h₂ := mul_nonneg hv.le (sq_nonneg ‖b‖)
    have za : ‖a‖^2=0 := (mul_eq_zero.mp (show u*‖a‖^2=0 by linarith)).resolve_left hu.ne'
    have zb : ‖b‖^2=0 := (mul_eq_zero.mp (show v*‖b‖^2=0 by linarith)).resolve_left hv.ne'
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp za),norm_eq_zero.mp (sq_eq_zero_iff.mp zb)⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- A whole-fiber claim has a checkable linear multiplier and a separate test at
its committed anchor. It imposes no condition on arbitrary vectors of the target kernel. -/
theorem whole_fiber_witness (F : X →ₗ[K] Y) (T : X →ₗ[K] V) (test : V →ₗ[K] Z) (x₀ : X) :
    (∀ x, F x=F x₀ → test (T x)=0) ↔
      test (T x₀)=0 ∧ ∃ witness : Y →ₗ[K] Z, witness.comp F=test.comp T := by
  constructor
  · intro h
    have anchor := h x₀ rfl
    refine ⟨anchor,Max.ExclusionCompleteness.exists_factor_of_ker_le F (test.comp T) ?_⟩
    intro x hx
    have hx' : F x=0 := hx
    have hsum := h (x+x₀) (by simp [hx'])
    simpa [LinearMap.mem_ker,anchor] using hsum
  · rintro ⟨anchor,witness,hw⟩ x hx
    calc test (T x) = witness (F x) := (LinearMap.congr_fun hw x).symm
         _ = witness (F x₀) := by rw [hx]
         _ = test (T x₀) := LinearMap.congr_fun hw x₀
         _ = 0 := anchor

/-- A candidate target outside the feasible image has an exact separating row
on the combined committed and proposed data, over the same input field. -/
theorem unreachable_witness (F : X →ₗ[K] Y) (T : X →ₗ[K] V) (x₀ : X) (v : V) :
    (¬∃ x, F x=F x₀ ∧ T x=v) ↔ ∃ w : (Y × V) →ₗ[K] K,
      w.comp (F.prod T)=0 ∧ w (F x₀,v)≠0 := by
  constructor
  · intro h
    apply Max.ExclusionCompleteness.exists_separator
    rintro ⟨x,hx⟩
    exact h ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
  · rintro ⟨w,hw,sep⟩ ⟨x,hx,hy⟩
    apply sep
    have e := LinearMap.congr_fun hw x
    simpa [hx,hy] using e

/-- On previously uncharged directions the current test may be replaced by the
raw physical kernel precisely when the same reachable inputs pass both tests. -/
theorem raw_intersection_iff (old : X →ₗ[K] J) (raw pulled : X →ₗ[K] D) :
    LinearMap.ker old ⊓ LinearMap.ker pulled = LinearMap.ker old ⊓ LinearMap.ker raw ↔
      ∀ x, old x=0 → (pulled x=0 ↔ raw x=0) := by
  constructor
  · intro h x hx
    have e := SetLike.ext_iff.mp h x
    simpa [Submodule.mem_inf,LinearMap.mem_ker,hx] using e
  · intro h
    ext x
    change (old x=0 ∧ pulled x=0) ↔ (old x=0 ∧ raw x=0)
    exact and_congr_right (h x)

end Fibers

end Max.WhitneyJumpKernelTransport
