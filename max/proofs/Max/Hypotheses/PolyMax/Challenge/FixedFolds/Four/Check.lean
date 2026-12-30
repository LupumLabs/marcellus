import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Samples

/-! # What the divided difference check proves -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

namespace Sample

variable {K : Type} [Field K] [CharP K 97] {ζ : K}

def Covers (ζ : K) (l : List Sample) (n : ℕ) (f : K → K) : Prop :=
  ∃ s : Finset K, s.card ≤ n ∧ ∀ y ∈ l, Digit.val ζ y.k = f (Digit.val ζ y.r) →
    Digit.val ζ y.r ∈ s

omit [CharP K 97] in
private theorem empty (ζ : K) (f : K → K) (n : ℕ) : Covers ζ [] n f :=
  ⟨∅,by simp,by simp⟩

private theorem ascend (h : ζ^4 = 5) {x : Sample} {xs : List Sample}
    (v : vertical (x::xs)) {n : ℕ} {f g : K → K}
    (step : ∀ z, f z - f (Digit.val ζ x.r) = (z-Digit.val ζ x.r) * g z)
    (ih : Covers ζ xs (n+1) f) (lower : Covers ζ (xs.map (lift x)) n g) :
    Covers ζ (x::xs) (n+1) f := by
  classical
  by_cases hx : Digit.val ζ x.k = f (Digit.val ζ x.r)
  · obtain ⟨s,size,mem⟩ := lower
    refine ⟨insert (Digit.val ζ x.r) s,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ size),?_⟩
    intro y hy ey
    rcases List.mem_cons.mp hy with rfl|hy
    · exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    apply mem (lift x y) (List.mem_map_of_mem hy)
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).1 y hy
    have inv := Digit.inv h ok
    rw [Digit.sub] at inv
    simp only [lift]
    rw [Digit.mul h,Digit.sub,hx,ey,step,mul_comm _ (g _),mul_assoc,inv,mul_one]
  obtain ⟨s,size,mem⟩ := ih
  refine ⟨s,size,?_⟩
  intro y hy ey
  rcases List.mem_cons.mp hy with rfl|hy
  · exact (hx ey).elim
  exact mem y hy ey

theorem lift_vertical {xs : List Sample} (x : Sample) (v : vertical xs) :
    vertical (xs.map (lift x)) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,vertical,Bool.and_eq_true,List.all_eq_true,List.forall_mem_map] at v ⊢
    exact ⟨v.1,ih v.2⟩

theorem vertical_unique {xs : List Sample} (h : ζ^4 = 5) (v : vertical xs)
    {x y : Sample} (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : Digit.val ζ x.r = Digit.val ζ y.r) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons u us ih =>
    have seen (z : Sample) (hz : z ∈ us) : Digit.val ζ z.r ≠ Digit.val ζ u.r := by
      have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).1 z hz
      simpa only [Digit.sub,sub_ne_zero] using Digit.ne h ok
    rcases List.mem_cons.mp hx with rfl|hx' <;> rcases List.mem_cons.mp hy with rfl|hy'
    · rfl
    · exact (seen y hy' eq.symm).elim
    · exact (seen x hx' eq).elim
    exact ih (Bool.and_eq_true_iff.mp v).2 hx' hy'

private theorem constant_case (h : ζ^4 = 5) {xs : List Sample} (d : distinct xs) (c : K) :
    Covers ζ xs 1 (fun _ => c) := by
  induction xs with
  | nil => exact empty _ _ _
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp d
    by_cases eq : Digit.val ζ x.k = c
    · refine ⟨{Digit.val ζ x.r},by simp,?_⟩
      intro y mem hit
      rcases List.mem_cons.mp mem with rfl|mem
      · simp
      exact (Digit.different_sound h (List.all_eq_true.mp head y mem) (hit.trans eq.symm)).elim
    obtain ⟨s,size,mem⟩ := ih tail
    refine ⟨s,size,?_⟩
    intro y hy ey
    rcases List.mem_cons.mp hy with rfl|hy
    · exact (eq ey).elim
    exact mem y hy ey

private theorem linear_case (h : ζ^4 = 5) {xs : List Sample} (v : vertical xs)
    (d : linear xs) (b c : K) : Covers ζ xs 2 (fun z => b*z+c) := by
  induction xs with
  | nil => exact empty _ _ _
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp d
    exact ascend h v (by intro; ring) (ih (Bool.and_eq_true_iff.mp v).2 tail)
      (constant_case h head b)

theorem quadratic_case (h : ζ^4 = 5) {xs : List Sample} (v : vertical xs)
    (d : quadratic xs) (a b c : K) : Covers ζ xs 3 (fun z => a*z^2+b*z+c) := by
  induction xs with
  | nil => exact empty _ _ _
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp d
    have tailv := (Bool.and_eq_true_iff.mp v).2
    exact ascend h v (by intro; ring) (ih tailv tail)
      (linear_case h (lift_vertical x tailv) head a (a*Digit.val ζ x.r+b))

end Sample

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
