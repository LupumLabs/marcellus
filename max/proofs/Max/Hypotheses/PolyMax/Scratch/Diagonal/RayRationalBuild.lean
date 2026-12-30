import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointApprox

/-! # Polynomial degrees for rational readings on one common open set

The denominator is required to be live on the full specified set.
Both numerator and denominator costs are retained under every operation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalBuild

open JointProbe MvPolynomial Set
set_option autoImplicit false
noncomputable section

variable {U : Set Space} {f g : Space → ℝ} {d e : ℕ}

def Build (U : Set Space) (f : Space → ℝ) (d : ℕ) :=
  ∃ R : JointProbe.Quotient, Low R d ∧ ∀ x ∈ U, read R.den x ≠ 0 ∧ ratio R x = f x

theorem fixed (c : ℝ) : Build U (fun _ => c) 0 := by
  refine ⟨⟨C c,1⟩,by simp [Low],?_⟩
  intro x _
  simp [ratio,JointProbe.read]

theorem coord (k : Fin 3) : Build U (fun x => x k) 1 := by
  refine ⟨⟨X k,1⟩,by simp [Low],?_⟩
  intro x _
  simp only [ratio,JointProbe.read,map_one,eval_X,div_one]
  exact ⟨one_ne_zero,rfl⟩

theorem Build.raise (h : Build U f d) (le : d ≤ e) : Build U f e := by
  obtain ⟨R,low,ok⟩ := h
  exact ⟨R,⟨low.1.trans le,low.2.trans le⟩,ok⟩

theorem Build.add (h : Build U f d) (k : Build U g e) :
    Build U (fun x => f x + g x) (d+e) := by
  obtain ⟨A,a,ha⟩ := h
  obtain ⟨B,b,hb⟩ := k
  refine ⟨⟨A.num*B.den + A.den*B.num,A.den*B.den⟩,
    ⟨(totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add a.1 b.2))
      ((totalDegree_mul ..).trans (Nat.add_le_add a.2 b.1))),
      (totalDegree_mul ..).trans (Nat.add_le_add a.2 b.2)⟩,?_⟩
  intro x hx
  dsimp only
  rw [← (ha x hx).2,← (hb x hx).2]
  have u := (ha x hx).1
  have v := (hb x hx).1
  simp only [ratio,JointProbe.read,map_mul,map_add] at u v ⊢
  exact ⟨mul_ne_zero u v,by field_simp⟩

theorem Build.mul (h : Build U f d) (k : Build U g e) :
    Build U (fun x => f x * g x) (d+e) := by
  obtain ⟨A,a,ha⟩ := h
  obtain ⟨B,b,hb⟩ := k
  refine ⟨⟨A.num*B.num,A.den*B.den⟩,⟨(totalDegree_mul ..).trans (Nat.add_le_add a.1 b.1),
    (totalDegree_mul ..).trans (Nat.add_le_add a.2 b.2)⟩,?_⟩
  intro x hx
  dsimp only
  rw [← (ha x hx).2,← (hb x hx).2]
  simp only [ratio,JointProbe.read,map_mul,div_mul_div_comm]
  exact ⟨mul_ne_zero (ha x hx).1 (hb x hx).1,trivial⟩

theorem Build.div (h : Build U f d) (k : Build U g e) (nz : ∀ x ∈ U, g x ≠ 0) :
    Build U (fun x => f x / g x) (d+e) := by
  obtain ⟨A,a,ha⟩ := h
  obtain ⟨B,b,hb⟩ := k
  refine ⟨JointApprox.divide 1 A B,⟨(totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact a.1)) b.2),
    (totalDegree_mul ..).trans (Nat.add_le_add a.2 b.1)⟩,?_⟩
  intro x hx
  exact ⟨JointApprox.legal _ (ha x hx).1 ((hb x hx).2.trans_ne (nz x hx)),by
    rw [JointApprox.evaluate,(ha x hx).2,(hb x hx).2,one_mul]⟩

theorem Build.sub (h : Build U f d) (k : Build U g e) :
    Build U (fun x => f x - g x) (d+e) := by
  simpa only [zero_add,neg_one_mul,sub_eq_add_neg] using h.add ((fixed (-1)).mul k)

theorem Build.pow (h : Build U f d) (m : ℕ) : Build U (fun x => f x ^ m) (d*m) := by
  induction m with
  | zero => simpa using fixed (U := U) 1
  | succ m ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul h

theorem sum {ι : Type} [Fintype ι] {F : ι → Space → ℝ} (h : ∀ i, Build U (F i) d) :
    Build U (fun x => ∑ i, F i x) (Fintype.card ι*d) := by
  classical
  rw [← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using fixed (U := U) 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
      using (h i).add ih

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalBuild
