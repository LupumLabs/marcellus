import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedTolerance
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSpine

/-! # Polynomial tests with transfer time as a fourth coordinate

The original three chart coordinates stay fixed. On the closed time
interval the absolute strengths are affine when the endpoints agree in
weak sign, including the deletion of a site at time one. The clock
can traverse the interval 2^k times, with time degree 2^k.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedForm

open MvPolynomial Conditioned SignSpread.EventModel JointWeakDeleteSpine

set_option autoImplicit false
noncomputable section

abbrev Coord := Option (Fin 3)
abbrev Params := Coord → ℝ

def space (a : Params) : Parameter := a ∘ some

def pack (w : ℝ × Parameter) : Params := fun k => k.elim w.1 w.2

def Aligned {n : ℕ} (q Q : Fin n → ℝ) : Prop :=
  ∀ i, (0 ≤ q i ∧ 0 ≤ Q i) ∨ (q i ≤ 0 ∧ Q i ≤ 0)

def Form (d : ℕ) (f : Params → ℝ) : Prop :=
  ∃ P : MvPolynomial Coord ℝ, P.totalDegree ≤ d ∧
    ∀ a, a none ∈ Set.Icc (0:ℝ) 1 → eval a P = f a

namespace Form

variable {d e n : ℕ} {f g : Params → ℝ}

theorem mono (hf : Form d f) (le : d ≤ e) : Form e f := by
  obtain ⟨P,deg,ev⟩ := hf
  exact ⟨P,deg.trans le,ev⟩

theorem congr (hf : Form d f) (eq : ∀ a, a none ∈ Set.Icc (0:ℝ) 1 → f a = g a) :
    Form d g := by
  obtain ⟨P,deg,ev⟩ := hf
  exact ⟨P,deg,fun a h => (ev a h).trans (eq a h)⟩

theorem spatial {u : Parameter → ℝ} (h : Degree d u) : Form d (fun a => u (space a)) := by
  obtain ⟨P,deg,ev⟩ := h
  exact ⟨rename some P,(totalDegree_rename_le ..).trans deg,
    fun a _ => (eval_rename _ _ _).trans (ev (space a))⟩

theorem const (r : ℝ) : Form 0 (fun _ => r) := spatial (Degree.const r)

theorem time : Form 1 (fun a => a none) :=
  ⟨X none,(totalDegree_X _).le,fun _ _ => eval_X _⟩

theorem add (hf : Form d f) (hg : Form d g) : Form d (fun a => f a + g a) := by
  obtain ⟨P,hP,u⟩ := hf
  obtain ⟨Q,hQ,v⟩ := hg
  exact ⟨P+Q,(totalDegree_add ..).trans (max_le hP hQ),fun a h => by rw [map_add,u a h,v a h]⟩

theorem sub (hf : Form d f) (hg : Form d g) : Form d (fun a => f a - g a) := by
  obtain ⟨P,hP,u⟩ := hf
  obtain ⟨Q,hQ,v⟩ := hg
  exact ⟨P-Q,(totalDegree_sub ..).trans (max_le hP hQ),fun a h => by rw [map_sub,u a h,v a h]⟩

theorem mul (hf : Form d f) (hg : Form e g) : Form (d+e) (fun a => f a * g a) := by
  obtain ⟨P,hP,u⟩ := hf
  obtain ⟨Q,hQ,v⟩ := hg
  exact ⟨P*Q,(totalDegree_mul ..).trans (Nat.add_le_add hP hQ),
    fun a h => by rw [map_mul,u a h,v a h]⟩

theorem scale (r : ℝ) (hf : Form d f) : Form d (fun a => r * f a) := by
  simpa only [zero_add] using (const r).mul hf

theorem pow (hf : Form d f) (k : ℕ) : Form (k*d) (fun a => f a ^ k) := by
  obtain ⟨P,hP,u⟩ := hf
  exact ⟨P^k,(totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hP),
    fun a h => by rw [map_pow,u a h]⟩

theorem sum {ι : Type*} (s : Finset ι) {u : ι → Params → ℝ}
    (h : ∀ i ∈ s, Form d (u i)) : Form d (fun a => ∑ i ∈ s, u i a) := by
  classical
  unfold Form at h
  choose! P deg ev using h
  refine ⟨∑ i ∈ s, P i,totalDegree_finsetSum_le deg,fun a ha => ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => ev i hi a ha

theorem determinant (A : Params → Mat) (h : ∀ i j, Form d (fun a => A a i j)) :
    Form (3*d) (fun a => (A a).det) := by
  have trip (i j k : Axis) := ((h 0 i).mul (h 1 j)).mul (h 2 k)
  simp only [Matrix.det_fin_three]
  exact (((((trip 0 1 2).sub (trip 0 2 1)).sub (trip 1 0 2)).add (trip 1 2 0)).add
    (trip 2 0 1) |>.sub (trip 2 1 0)).mono (by omega)

end Form

def foldTime (t : ℝ) := 4*t*(1-t)

def clock : ℕ → ℝ → ℝ
  | 0 => id
  | k+1 => fun t => clock k (foldTime t)

theorem turn (k : ℕ) (t : ℝ) : clock (k+1) t = foldTime (clock k t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact ih (foldTime t)

theorem admits (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    clock k t ∈ Set.Icc (0:ℝ) 1 := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [turn,foldTime]
    exact ⟨mul_nonneg (mul_nonneg (by norm_num) ih.1) (sub_nonneg.mpr ih.2),
      by nlinarith [sq_nonneg (2*clock k t - 1)]⟩

namespace Form

variable {n : ℕ}

theorem timing (k : ℕ) : Form (2^k) (fun a => clock k (a none)) := by
  induction k with
  | zero => exact time
  | succ k ih =>
    refine (((ih.scale 4).mul (((const 1).mono (Nat.zero_le _)).sub ih)).mono
      (by rw [pow_succ,mul_two])).congr fun a _ => ?_
    rw [turn]
    rfl

theorem strength (q Q : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    Form (2^k) (fun a => load q Q (clock k (a none)) i) :=
  ((const (q i)).mono (Nat.zero_le _)).add ((timing k).mul (const (Q i - q i)))

theorem absolute {q Q : Fin n → ℝ} (sign : Aligned q Q) (k : ℕ) (i : Fin n) :
    Form (2^k) (fun a => |load q Q (clock k (a none)) i|) := by
  have eq (a : Params) : load q Q (clock k (a none)) i =
      (1 - clock k (a none)) * q i + clock k (a none) * Q i := by
    simp only [load, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rcases sign i with ⟨l,r⟩ | ⟨l,r⟩
  · refine (strength q Q k i).congr fun a ha => (abs_of_nonneg ?_).symm
    have hz := admits k ha
    rw [eq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) l) (mul_nonneg hz.1 r)
  · refine ((strength q Q k i).scale (-1)).congr fun a ha => ?_
    have nonpos : load q Q (clock k (a none)) i ≤ 0 := by
      have hz := admits k ha
      rw [eq]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.2) l)
        (mul_nonpos_of_nonneg_of_nonpos hz.1 r)
    rw [neg_one_mul,abs_of_nonpos nonpos]

end Form

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedForm
