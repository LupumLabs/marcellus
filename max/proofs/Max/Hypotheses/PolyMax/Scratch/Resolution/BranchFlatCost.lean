import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatMoment

/-! # Operator bounds for multiplication on signed point samples

A cost bound controls every moment of every signed weight array after
multiplication by an observation. The bounds compose under sums and
products. On a unit box all coordinate powers have cost at most one.
If their m-th powers have cost strictly below one, taking a supremum over
all monomials forces the sample size to be at most m³.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCost

open BranchFlatMoment Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} [Fintype ι] {v : ι → Space} {f g : ι → ℝ}
variable {a b A B : ℝ} {m : ℕ}

/-- Operator bound for multiplication, in the supremum norm of the moments. -/
structure Cost (v : ι → Space) (f : ι → ℝ) (A : ℝ) : Prop where
  pos : 0 ≤ A
  control : ∀ {u : ι → ℝ} {M : ℝ}, 0 ≤ M → Profile v u M →
    Profile v (fun i => u i * f i) (A*M)

theorem Cost.mono (h : Cost v f A) (le : A ≤ B) : Cost v f B :=
  ⟨h.pos.trans le,fun hm hM d =>
    (h.control hm hM d).trans (mul_le_mul_of_nonneg_right le hm)⟩

theorem Cost.congr (h : Cost v f A) (eq : ∀ i, f i = g i) : Cost v g A :=
  (funext eq : f = g) ▸ h

theorem constant (a : ℝ) (v : ι → Space) : Cost v (fun _ => a) |a| := by
  refine ⟨abs_nonneg _,?_⟩
  intro u M _ hM d
  have eq : moment v (fun i => u i * a) d = a * moment v u d := by
    rw [moment,moment,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [eq,abs_mul]
  exact mul_le_mul_of_nonneg_left (hM d) (abs_nonneg _)

theorem power (v : ι → Space) (j : Fin 3) (k : ℕ) :
    Cost v (fun i => v i j ^ k) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro u M _ hM d
  have eq (z : Space) : mon (Pi.single j k+d) z = z j ^ k * mon d z := by
    rw [mon_add,mon_single]
  rw [one_mul]
  apply le_trans _ (hM (Pi.single j k+d))
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun i _ => by rw [eq,mul_assoc]

theorem coord (v : ι → Space) (j : Fin 3) : Cost v (fun i => v i j) 1 := by
  simpa only [pow_one] using power v j 1

theorem Cost.add (h : Cost v f A) (l : Cost v g B) :
    Cost v (fun i => f i + g i) (A+B) := by
  refine ⟨add_nonneg h.pos l.pos,?_⟩
  intro u M hm hM d
  have first := h.control hm hM d
  have second := l.control hm hM d
  simp only [moment,mul_add,add_mul,sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add first second)

theorem Cost.mul (h : Cost v f A) (l : Cost v g B) :
    Cost v (fun i => f i * g i) (A*B) := by
  refine ⟨mul_nonneg h.pos l.pos,?_⟩
  intro u M hm hM
  simpa only [mul_assoc,mul_left_comm B A] using
    l.control (mul_nonneg h.pos hm) (h.control hm hM)

theorem Cost.scale (h : Cost v f A) (a : ℝ) :
    Cost v (fun i => a * f i) (|a| * A) := (constant a v).mul h

theorem Cost.neg (h : Cost v f A) : Cost v (fun i => -f i) A := by
  simpa using h.scale (-1)

theorem Cost.sub (h : Cost v f A) (l : Cost v g B) :
    Cost v (fun i => f i - g i) (A+B) := by simpa only [sub_eq_add_neg] using h.add l.neg

theorem Cost.pow (h : Cost v f A) (d : ℕ) : Cost v (fun i => f i ^ d) (A^d) := by
  induction d with
  | zero => simpa using constant 1 v
  | succ d ih => simpa only [pow_succ] using ih.mul h

theorem total {J : Type} [Fintype J] {w : J → ι → ℝ} {p : J → ℝ}
    (h : ∀ j, Cost v (w j) (p j)) : Cost v (fun i => ∑ j, w j i) (∑ j, p j) := by
  refine ⟨sum_nonneg (fun j _ => (h j).pos),?_⟩
  intro u M hm hM d
  simp only [moment,mul_sum,sum_mul]
  rw [sum_comm]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (h j).control hm hM d)

theorem Cost.point (h : Cost v f A) (box : UnitBox v) (i : ι) : |f i| ≤ A := by
  classical
  let w : ι → ℝ := fun j => if i = j then 1 else 0
  have bd : Profile v w 1 := by
    have eq : ∑ j, |w j| = 1 := by
      rw [sum_eq_single i (fun j _ ne => by simp [w,ne.symm]) (by simp)]
      simp [w]
    simpa only [eq] using bounded box w
  simpa [moment,mon_zero,w] using h.control zero_le_one bd 0

/-- If every high power is a strict contraction, no large finite sample can exist. -/
theorem count (inj : Function.Injective v) (box : UnitBox v) (small : A < 1)
    (cost : ∀ j, Cost v (fun i => v i j ^ m) A) : Fintype.card ι ≤ m^3 := by
  by_contra! many
  obtain ⟨u,nz,kill⟩ := annihilator v many
  let S := Set.range fun d => |moment v u d|
  have bd : BddAbove S := ⟨_,Set.forall_mem_range.mpr (bounded box u)⟩
  let M := sSup S
  have all : Profile v u M := fun d => le_csSup bd (Set.mem_range_self d)
  have mp : 0 < M := by
    by_contra! no
    exact nz (separate inj (fun d => abs_nonpos_iff.mp ((all d).trans no)))
  suffices low : M ≤ A*M from (mul_lt_of_lt_one_left mp small).not_ge low
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨d,rfl⟩
  change |moment v u d| ≤ A*M
  by_cases h : ∀ j, d j < m
  · rw [kill d h,abs_zero]
    exact mul_nonneg (cost 0).pos mp.le
  push Not at h
  obtain ⟨j,ge⟩ := h
  let r := d - Pi.single j m
  have eq : d = Pi.single j m + r := by
    ext k
    by_cases e : k = j
    · subst k
      simp [r,Nat.add_sub_of_le ge]
    simp [r,Pi.single_eq_of_ne e]
  rw [eq]
  simpa only [moment,mon_add,mon_single,mul_assoc] using (cost j).control mp.le all r

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFlatCost
