import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four.Digit

/-! # Reflecting univariate polynomial calculations -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four


set_option autoImplicit false
section

structure Tape where
  data : List Digit

namespace Tape

def join : List Digit → List Digit → List Digit
  | [], ys => ys
  | xs, [] => xs
  | u::us, v::vs => (u+v) :: join us vs

def conv : List Digit → List Digit → List Digit
  | [], _ => []
  | u::us, vs => join (vs.map (u*·)) (0 :: conv us vs)

instance : Add Tape := ⟨fun x y => ⟨join x.data y.data⟩⟩
instance : Sub Tape := ⟨fun x y => ⟨join x.data (y.data.map (0-·))⟩⟩
instance : Mul Tape := ⟨fun x y => ⟨conv x.data y.data⟩⟩

def const (u : Digit) : Tape := ⟨[u]⟩
def var : Tape := ⟨[0,1]⟩

def zero (x : Tape) : Bool := x.data.all (fun u => decide (u = 0))

variable {R : Type} [CommRing R] [CharP R 97] {ζ : R}

def run (ζ x : R) : List Digit → R
  | [] => 0
  | u::us => Digit.val ζ u + x * run ζ x us

def value (ζ x : R) (f : Tape) := run ζ x f.data

omit [CharP R 97] in
theorem eval_const (ζ x : R) (u : Digit) : value ζ x (const u) = Digit.val ζ u := by
  simp [value,const,run]

omit [CharP R 97] in
theorem eval_var (ζ x : R) : value ζ x var = x := by
  simp [value,var,run]

theorem eval_join (ζ x : R) (l m : List Digit) :
    run ζ x (join l m) = run ζ x l + run ζ x m := by
  induction l generalizing m with
  | nil => simp [join,run]
  | cons u us ih =>
    cases m with
    | nil => simp [join,run]
    | cons v vs =>
      rw [join,run,run,run,ih,Digit.add]
      ring

theorem eval_scale (h : ζ^4 = 5) (x : R) (u : Digit) (l : List Digit) :
    run ζ x (l.map (u*·)) = Digit.val ζ u * run ζ x l := by
  induction l with
  | nil => simp [run]
  | cons v vs ih =>
    rw [List.map_cons,run,run,ih,Digit.mul h]
    ring

theorem eval_neg (ζ x : R) (l : List Digit) :
    run ζ x (l.map (0-·)) = -run ζ x l := by
  induction l with
  | nil => simp [run]
  | cons v vs ih =>
    rw [List.map_cons,run,run,ih,Digit.sub,Digit.zero]
    ring

theorem eval_conv (h : ζ^4 = 5) (x : R) (l m : List Digit) :
    run ζ x (conv l m) = run ζ x l * run ζ x m := by
  induction l with
  | nil => simp [conv,run]
  | cons v vs ih =>
    rw [conv,eval_join,eval_scale h,run,run,ih,Digit.zero]
    ring

theorem transport (h : ζ^4 = 5) (x : R) : Preserves (value ζ x) := by
  refine ⟨fun p q => eval_join _ _ _ _,?_,fun p q => eval_conv h _ _ _⟩
  intro p q
  change run ζ x (join p.data (q.data.map (0-·))) = _
  rw [eval_join,eval_neg,sub_eq_add_neg]
  rfl

omit [CharP R 97] in
theorem eval_zero (ζ x : R) {l : Tape} (hz : zero l) : value ζ x l = 0 := by
  obtain ⟨l⟩ := l
  have vanish : ∀ u ∈ l, u = 0 := fun u hu => of_decide_eq_true (List.all_eq_true.mp hz u hu)
  change run ζ x l = 0
  clear hz
  induction l with
  | nil => rfl
  | cons u us ih =>
    rw [run,vanish u (by simp),Digit.zero,
      ih (fun v hv => vanish v (by simp [hv]))]
    ring

theorem eval_eq (h : ζ^4 = 5) (x : R) {l m : Tape} (hz : zero (l-m)) :
    value ζ x l = value ζ x m := by
  rw [← sub_eq_zero,← (transport h x).sub]
  exact eval_zero _ _ hz

omit [CharP R 97] in
theorem eval_append (ζ x : R) (l m : List Digit) :
    run ζ x (l++m) = run ζ x l + x^l.length * run ζ x m := by
  induction l with
  | nil => simp [run]
  | cons u us ih => rw [List.cons_append,run,run,ih,List.length_cons,pow_succ]; ring

omit [CharP R 97] in
theorem eval_reverse (ζ x y : R) (eq : x*y = 1) (l : List Digit) :
    x * run ζ x l.reverse = x^l.length * run ζ y l := by
  induction l with
  | nil => simp [run]
  | cons u us ih =>
    rw [List.reverse_cons,eval_append,List.length_reverse,run,run,run,List.length_cons,pow_succ]
    linear_combination ih - x^us.length * run ζ y us * eq

end Tape

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Four
