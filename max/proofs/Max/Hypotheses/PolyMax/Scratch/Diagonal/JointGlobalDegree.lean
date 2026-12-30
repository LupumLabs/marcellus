import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalGraph

/-! # Degree bookkeeping for three spatial coordinates and one radius -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalDegree

open JointGlobalGraph Finset Polynomial

set_option autoImplicit false
noncomputable section

def Low (a b : ℕ) (f : Z → ℝ) := f ∈ Bidegree.level (Fin 3) Unit (a,b)

variable {a b c d : ℕ} {f g : Z → ℝ} {ι : Type*}

theorem Low.raise (h : Low a b f) (ac : a ≤ c) (bd : b ≤ d) : Low c d f :=
  Bidegree.mono (a := (a,b)) (b := (c,d)) ⟨ac,bd⟩ h

theorem const (a b : ℕ) (t : ℝ) : Low a b (fun _ => t) := Bidegree.constant _ _

theorem Low.scale (h : Low a b f) (t : ℝ) : Low a b (fun z => t * f z) :=
  (Bidegree.level (Fin 3) Unit (a,b)).smul_mem t h

theorem Low.add (h : Low a b f) (k : Low a b g) : Low a b (fun z => f z + g z) :=
  (Bidegree.level (Fin 3) Unit (a,b)).add_mem h k

theorem Low.sub (h : Low a b f) (k : Low a b g) : Low a b (fun z => f z - g z) :=
  (Bidegree.level (Fin 3) Unit (a,b)).sub_mem h k

theorem Low.mul (h : Low a b f) (k : Low c d g) :
    Low (a+c) (b+d) (fun z => f z * g z) :=
  Bidegree.mul (a := (a,b)) (b := (c,d)) h k

theorem Low.pow (h : Low a b f) (k : ℕ) : Low (k*a) (k*b) (fun z => f z ^ k) := by
  have e := Bidegree.pow (a := (a,b)) h k
  rw [show k • ((a,b) : Bidegree.Degree) = (k*a,k*b) by ext <;> simp] at e
  exact e

theorem sums (T : Finset ι) (f : ι → Z → ℝ) (h : ∀ i ∈ T, Low a b (f i)) :
    Low a b (fun z => ∑ i ∈ T, f i z) := by
  unfold Low at *
  convert (Bidegree.level (Fin 3) Unit (a,b)).sum_mem h using 1
  ext z
  rw [Finset.sum_apply]

theorem product (T : Finset ι) (f : ι → Z → ℝ) (h : ∀ i ∈ T, Low a b (f i)) :
    Low (T.card*a) (T.card*b) (fun z => ∏ i ∈ T, f i z) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _ _ _
  | @insert i T ne ih =>
    have e := (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [prod_insert ne,card_insert_of_notMem ne,add_mul,one_mul]
    rwa [add_comm a,add_comm b] at e

theorem spatial (i : Fin 3) : Low 1 0 (fun z => z.1 i) := Bidegree.left_mem _
theorem radial : Low 0 1 (fun z => z.2 ()) := Bidegree.right_mem _

def degrees (B s : ℕ) (i : Option (Fin 3)) : Bidegree.Degree :=
  i.elim (B,2) fun _ => (s*B,s)

theorem price (B s : ℕ) : Bidegree.budget (degrees B s) 3 = 5*(s*B)^3 := by
  rw [Bidegree.budget,Fintype.prod_option]
  simp only [degrees,Option.elim_none,Option.elim_some,Bidegree.factor,
    prod_const,card_univ,Fintype.card_fin]
  have e (a b c d : ℕ) :
      ((C a * X + C b) * (C c * X + C d)^3).coeff 3 = b*c^3 + 3*a*c^2*d := by
    rw [show (C a * X + C b) * (C c * X + C d)^3 =
      C (a*c^3) * X^4 + C (b*c^3+3*a*c^2*d)*X^3 +
      C (3*b*c^2*d+3*a*c*d^2)*X^2 + C (3*b*c*d^2+a*d^3)*X^1 + C (b*d^3)*X^0 by
        simp only [map_mul,map_add,map_pow,map_ofNat]; ring]
    simp only [coeff_add,coeff_C_mul_X_pow]
    simp
  rw [e]
  ring

theorem count {F : Z → Y} {B s : ℕ} {κ : Type*} [Fintype κ] {z : κ → Z}
    (inj : Function.Injective z) (head : Low B 2 (fun y => F y none))
    (body : ∀ k, Low (s*B) s (fun y => F y (some k)))
    (zero : ∀ k, F (z k) = 0) (simple : ∀ k, Function.Bijective (fderiv ℝ F (z k))) :
    Fintype.card κ ≤ 5*(s*B)^3 := by
  have h := Bidegree.bound (F := F) (degrees B s) (by simp)
    (fun i => by cases i; exact head; exact body _) inj zero simple
  rwa [Fintype.card_fin,price] at h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointGlobalDegree
