import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMoment

/-! # Lipschitz control at either type of endpoint

The shifted span varies by at most 38 times the distance moved.
Two physical nodes, or two anchor nodes, therefore have a common
separation upper bound. The bound compares like types only.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMove

open RayRationalFrame RayShiftFrame RayShiftNodes RayShiftMetric
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {f : Chart n} {x : Space} {β r : ℝ}
  {i j : Fin n}

theorem combine {a b c d R u v : ℝ} (rp : 0 ≤ R) (sm : Small β)
    (h : |a-b| * R ≤ u) (g : |c-d| * R ≤ v) :
    |(a + β*c) - (b + β*d)| * R ≤ u + v := by
  rw [add_sub_add_comm,← mul_sub]
  apply (mul_le_mul_of_nonneg_right (abs_add_le ..) rp).trans
  rw [add_mul,abs_mul,mul_assoc]
  exact add_le_add h ((mul_le_of_le_one_left (by positivity)
    (by rw [abs_of_nonneg sm.1]; exact sm.2.trans (by norm_num))).trans g)

variable [NeZero n]

theorem change (h : Fits p f x) (sm : Small β) (i j : Fin n) :
    |factor p f β i x - factor p f β j x| * large p x i j ≤ 8 * dist (p i) (p j) := by
  have rp := (RayShiftMetric.positive h i j).le
  rw [factor,factor]
  exact (combine rp sm (by simp : |(33/32:ℝ) - 33/32| * large p x i j ≤ 0)
    (combine rp sm (radial_pair h i j).1
      (combine rp sm (axis_move h i j 0)
        (combine rp sm (axis_move h i j 1) (axis_move h i j 2))))).trans_eq (by ring)

theorem stretch (h : Fits p f x) (sm : Small β) (i : Fin n) :
    dist x (p i) ≤ span p f β i x ∧ H p f i x ≤ span p f β i x := by
  have z : H p f i x ≤ span p f β i x :=
    le_mul_of_one_le_left (RayShiftFrame.positive h.pos _).le (factor_le h.pos sm _).1.le
  exact ⟨(bounds h i).1.le.trans z,z⟩

theorem span_move (h : Fits p f x) (sm : Small β) (i j : Fin n) :
    |span p f β i x-span p f β j x| ≤ 38 * dist (p i) (p j) := by
  have hi : H p f j x ≤ 9/2 * large p x i j :=
    (bounds h j).2.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))
  rw [span,span,show factor p f β i x * H p f i x - factor p f β j x * H p f j x =
    factor p f β i x * (H p f i x - H p f j x) +
    (factor p f β i x-factor p f β j x)*H p f j x by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos (fpos h.pos sm _),abs_of_pos (RayShiftFrame.positive h.pos _)]
  have a := mul_le_mul (factor_le h.pos sm i).2
    (h_move (p := p) (f := f) (x := x) i j)
    (abs_nonneg _) (by norm_num)
  linarith only [a,mul_le_mul_of_nonneg_left hi
    (abs_nonneg (factor p f β i x-factor p f β j x)),change h sm i j,dist_nonneg
      (x := p i) (y := p j)]

def endAt (p : Fin n → Space) (f : Chart n) (b : Bool) (i : Fin n) (x : Space) :=
  if b then dist x (p i) else H p f i x

theorem ratio (h : Fits p f x) (sm : Small β) (b : Bool) (i : Fin n) :
    rate p f (i,b) x / factor p f β i x = endAt p f b i x / span p f β i x := by
  have a := RayShiftFrame.positive h.pos i
  have c := fpos h.pos sm i
  cases b <;> simp only [rate,endAt,span,Bool.false_eq_true,if_false,if_true] <;>
    field_simp

theorem move (h : Fits p f x) (sm : Small β) (l : r ≤ dist x (p i))
    (j : Fin n) (b : Bool) :
    |node p f β (i,b) x - node p f β (j,b) x| * r ≤ 78 * dist (p i) (p j) := by
  let z := fun k => endAt p f b k x / span p f β k x
  have ok (k) : |z k| ≤ 1 := by
    have t := fraction h sm (k,b)
    change |endAt .. / span ..| ≤ _
    rw [← ratio h sm b k]
    rw [abs_of_nonneg (by linarith only [t.1])]
    exact t.2.trans (by norm_num)
  have hi : |endAt p f b i x-endAt p f b j x| ≤ dist (p i) (p j) := by
    cases b
    · exact h_move ..
    exact RaySeriesDistance.compare ..
  have near : |z i-z j| * r ≤ 39 * dist (p i) (p j) := by
    refine (RaySeriesDistance.divide (spos h.pos sm i) (spos h.pos sm j)
      (l.trans (stretch h sm i).1)).trans ?_
    exact (add_le_add hi (mul_le_mul (ok j) (span_move h sm i j) (abs_nonneg _)
      zero_le_one)).trans_eq (by ring)
  have sum : |z i+z j| ≤ 2 :=
    (abs_add_le ..).trans ((add_le_add (ok i) (ok j)).trans_eq (by norm_num))
  have eq : node p f β (i,b) x-node p f β (j,b) x = -(z i-z j)*(z i+z j) := by
    simp only [node,ratio h sm,z]
    ring
  rw [eq,abs_mul,abs_neg,mul_right_comm]
  exact (mul_le_mul near sum (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayShiftMove
