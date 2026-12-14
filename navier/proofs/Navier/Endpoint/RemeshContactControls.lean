import Navier.Endpoint.RemeshContact
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Real.Sqrt

/-! Physical error propagation and exact conserved controls for first contact after remeshing. -/

namespace Navier.Endpoint.RemeshContactControls

noncomputable section

open Set FirstReach
open scoped NNReal

/-- The transfer occurs before propagation. Both fresh defects are in their target metrics. -/
structure Window where
  K : ℝ≥0
  δ : ℝ≥0
  L : ℝ≥0
  d : ℝ≥0

def Window.bound (w : Window) (e : ℝ) : ℝ := w.L*(w.K*e + w.δ) + w.d

def Window.gain (w : Window) : ℝ := w.L*w.K
def Window.fresh (w : Window) : ℝ := w.L*w.δ+w.d

theorem Window.affine (w : Window) (e : ℝ) : w.bound e = w.gain*e+w.fresh := by
  unfold Window.bound Window.gain Window.fresh
  ring

theorem Window.monotone (w : Window) : Monotone w.bound := by
  intro x y h
  rw [w.affine,w.affine]
  exact add_le_add (mul_le_mul_of_nonneg_left h (show 0 ≤ w.gain from mul_nonneg w.L.coe_nonneg w.K.coe_nonneg)) le_rfl

section Metric

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- The local error ledger compares the endpoint with the propagated lift of the old
exact state. Only the two indicated pairs need gain estimates. -/
theorem lifted_step (w : Window) (lift : X → Y) (flow : Y → Z)
    (old exact : X) (newState : Y) (endpoint : Z) {e : ℝ}
    (start : dist old exact ≤ e)
    (comparison : dist (lift old) (lift exact) ≤ w.K * dist old exact)
    (transfer : dist newState (lift old) ≤ w.δ)
    (propagate : dist (flow newState) (flow (lift exact)) ≤ w.L * dist newState (lift exact))
    (defect : dist endpoint (flow newState) ≤ w.d) :
    dist endpoint (flow (lift exact)) ≤ w.bound e := by
  have join := (dist_triangle newState (lift old) (lift exact)).trans (add_le_add transfer
    (comparison.trans (mul_le_mul_of_nonneg_left start w.K.coe_nonneg)))
  have end_dist := (dist_triangle endpoint (flow newState) (flow (lift exact))).trans
    (add_le_add defect (propagate.trans (mul_le_mul_of_nonneg_left join w.L.coe_nonneg)))
  simpa only [Window.bound,add_comm] using end_dist

/-- In a common ambient metric, changing representations adds the measured mismatch to the
retained physical error at the same time, before any evolution is performed. -/
theorem common_ambient {old newState exact : X} {e δ : ℝ}
    (retained : dist old exact ≤ e) (transfer : dist newState old ≤ δ) :
    dist newState exact ≤ e+δ := by
  rw [add_comm]
  exact (dist_triangle _ old _).trans (add_le_add transfer retained)

/-- The admitted state error controls the same physical guard, with independent observation
and threshold errors. The guard need only be Lipschitz at this pair of physical states. -/
theorem observed_guard (g : Z → ℝ) {G : ℝ≥0} {x y : Z} {q θ θhat ν r η : ℝ}
    (state : dist y x ≤ r) (gain : |g y-g x| ≤ G*dist y x)
    (readout : |q-g y| ≤ ν) (threshold : |θhat-θ| ≤ η) :
    |(q-θhat)-(g x-θ)| ≤ ν+G*r+η := by
  have triangle := abs_sub_le q (g y) (g x)
  have total := abs_sub ((q-g x)) (θhat-θ)
  rw [show (q-θhat)-(g x-θ) = (q-g x)-(θhat-θ) by ring]
  exact total.trans <| add_le_add (triangle.trans <| add_le_add readout
    (gain.trans (mul_le_mul_of_nonneg_left state G.coe_nonneg))) threshold

/-- The transport bound relates the propagated lift to the independently specified physical
reference. The guard is evaluated on that reference at the same physical time. -/
theorem guard_after_remesh (w : Window) (lift : X → Y) (flow : Y → Z) (g : Z → ℝ)
    (old exact : X) (newState : Y) (endpoint reference : Z) {G ρ : ℝ≥0} {e q θ θhat ν η : ℝ}
    (comparison : LipschitzWith w.K lift) (propagate : LipschitzWith w.L flow)
    (guardGain : LipschitzWith G g) (start : dist old exact ≤ e)
    (transfer : dist newState (lift old) ≤ w.δ) (defect : dist endpoint (flow newState) ≤ w.d)
    (transport : dist (flow (lift exact)) reference ≤ ρ)
    (reading : |q-g endpoint| ≤ ν) (threshold : |θhat-θ| ≤ η) :
    |(q-θhat)-(g reference-θ)| ≤ ν+G*(w.bound e+ρ)+η := by
  have lifted := lifted_step w lift flow old exact newState endpoint start
    (comparison.dist_le_mul _ _) transfer (propagate.dist_le_mul _ _) defect
  have physical := (dist_triangle endpoint (flow (lift exact)) reference).trans
    (add_le_add lifted transport)
  exact observed_guard g physical ((Real.dist_eq _ _).symm ▸ guardGain.dist_le_mul _ _)
    reading threshold

end Metric

/-- A scalar physical realization attains every charged error with the same sign.
In particular the transfer defect is amplified by the subsequent evolution gain. -/
theorem scalar_ledger_sharp (w : Window) (e : ℝ≥0) :
    let lift (x : ℝ) := w.K*x
    let flow (x : ℝ) := w.L*x
    let v := lift e+w.δ
    let y := flow v+w.d
    dist (e : ℝ) 0 = e ∧ dist v (lift e) = w.δ ∧ dist y (flow v) = w.d ∧
      dist y (flow (lift 0)) = w.bound e := by
  dsimp only
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg e.coe_nonneg,add_sub_cancel_left,
    abs_of_nonneg w.δ.coe_nonneg,abs_of_nonneg w.d.coe_nonneg,mul_zero,true_and,Window.bound]
  exact abs_of_nonneg (add_nonneg (mul_nonneg w.L.coe_nonneg
    (add_nonneg (mul_nonneg w.K.coe_nonneg e.coe_nonneg) w.δ.coe_nonneg)) w.d.coe_nonneg)

/-- Previous defects are multiplied by every downstream gain, in chronological order. -/
def downstream (ws : List Window) : ℝ := (ws.map Window.gain).prod

def freshSum (ws : List Window) : ℝ :=
  List.rec (motive := fun _ => ℝ) 0 (fun w tail acc => downstream tail*w.fresh+acc) ws

theorem composed_ledger (ws : List Window) (e : ℝ) :
    ws.foldl (fun r w => w.bound r) e = downstream ws*e + freshSum ws := by
  induction ws generalizing e with
  | nil => simp [downstream,freshSum]
  | cons w ws ih =>
    rw [List.foldl_cons,ih,w.affine]
    change downstream ws * (w.gain*e+w.fresh) + freshSum ws =
      (w.gain*downstream ws)*e+(downstream ws*w.fresh+freshSum ws)
    ring

theorem history_bound (w : ℕ → Window) (error : ℕ → ℝ)
    (steps : ∀ i, error (i+1) ≤ (w i).bound (error i)) (n : ℕ) :
    error n ≤ downstream ((List.range n).map w)*error 0 + freshSum ((List.range n).map w) := by
  rw [← composed_ledger]
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simpa only [List.range_succ,List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,
      List.foldl_nil] using (steps n).trans ((w n).monotone ih)

/-- A conserved two-component positive background with physical guard equal to the perturbation. -/
def two (v : ℝ) : ℝ × ℝ := (1+v,1-v)

theorem two_state (v : ℝ) :
    (two v).1+(two v).2 = 2 ∧ (two v).1-1 = v := by
  dsimp [two]
  constructor <;> ring

theorem two_dist (u v : ℝ) : dist (two u) (two v) = |u-v| := by
  rw [Prod.dist_eq]
  simp only [two,Real.dist_eq]
  rw [show 1+u-(1+v)=u-v by ring,show 1-u-(1-v)=-(u-v) by ring,abs_neg,max_self]

/-- An edge of duration one starting at elapsed time one has a strictly negative guard
through both endpoints. The complete positive total-two history already touched zero
at episode time 1/2, where an unshifted edge read would give a different value. -/
theorem nonzero_clock_edge_absence :
    let history : RemeshContact.EpisodeHistory (ℝ × ℝ) :=
      ⟨fun t => two (-(t-1/2)^2/4)⟩
    let read (v : ℝ × ℝ) := v.1 - 1
    Continuous history.state ∧
    (∀ t ∈ Icc (0 : ℝ) 2, let v := history.state t
      0 < v.1 ∧ 0 < v.2 ∧ v.1 + v.2 = 2) ∧
    IsFirstReach (fun t => read (history.state t)) 0 (1/2) ∧
    (∀ dt ∈ Icc (0 : ℝ) 1, read (history.atOffset 1 dt) ≤ -(1/16)) ∧
    (∀ t ∈ Icc (1 : ℝ) 2, read (history.state t) < 0) ∧
    read (history.atOffset 1 (1/2)) = -(1/4) ∧ read (history.state (1/2)) = 0 ∧
    ¬ (∀ t ∈ Ico (0 : ℝ) 1, read (history.state t) < 0) := by
  intro history read
  have observed (t : ℝ) : read (history.state t) = -(t-1/2)^2/4 := (two_state _).2
  have edge (dt : ℝ) (ht : dt ∈ Icc (0 : ℝ) 1) :
      read (history.atOffset 1 dt) ≤ -(1/16) := by
    rw [RemeshContact.EpisodeHistory.atOffset, observed]
    nlinarith only [mul_nonneg ht.1 (show 0 ≤ dt+1 by linarith [ht.1])]
  refine ⟨?_, ?_, ?_, edge, ?_, ?_, ?_, ?_⟩
  · dsimp [history, two]
    fun_prop
  · intro t ht
    refine ⟨?_, ?_, (two_state _).1⟩
    · change 0 < 1 + -(t-1/2)^2/4
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ t+1 by linarith [ht.1])]
    · change 0 < 1 - (-(t-1/2)^2/4)
      nlinarith only [sq_nonneg (t-1/2)]
  · refine ⟨by norm_num, by rw [observed]; norm_num, ?_⟩
    intro t ht
    rw [observed]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr ht.2.ne)))
      (by norm_num)
  · intro t ht
    have h := edge (t-1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [history.atOffset_sub] at h
    exact h.trans_lt (by norm_num)
  · rw [RemeshContact.EpisodeHistory.atOffset, observed]
    norm_num
  · rw [observed]
    norm_num
  · intro before
    have hit := before (1/2) (by norm_num)
    rw [observed] at hit
    norm_num at hit

/-- Averaging on the total-two inventory slice is the constant state (1,1). -/
def averageTwo (_ : {v : ℝ × ℝ // v.1 + v.2 = 2}) : ℝ × ℝ := (1,1)

theorem averageTwo_conserves (x : {v : ℝ × ℝ // v.1 + v.2 = 2}) :
    (averageTwo x).1 + (averageTwo x).2 = x.val.1 + x.val.2 := by
  rw [x.property]
  norm_num [averageTwo]

/-- The exact start, transfer, evolution, readout and threshold all have zero local error.
The physical first coordinate changes sign about 5/4. Its discrepancy attains the separate
transport charge in the product supremum metric. -/
theorem conservative_average_crosses_threshold :
    let reference : ℝ × ℝ := (3/2,1/2)
    let exact : {v : ℝ × ℝ // v.1 + v.2 = 2} := ⟨reference, by norm_num⟩
    let endpoint : ℝ × ℝ := (1,1)
    let w : Window := ⟨0,0,1,0⟩
    LipschitzWith w.K averageTwo ∧ LipschitzWith w.L (id : (ℝ × ℝ) → ℝ × ℝ) ∧
    LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) ∧
    dist exact exact = 0 ∧ dist endpoint (averageTwo exact) = 0 ∧
    dist endpoint (id endpoint) = 0 ∧ |(1 : ℝ)-endpoint.1| = 0 ∧
    |(5/4 : ℝ)-5/4| = 0 ∧ w.bound 0 = 0 ∧
    endpoint.1 + endpoint.2 = reference.1 + reference.2 ∧
    dist (id (averageTwo exact)) reference = 1/2 ∧
    endpoint.1-5/4 = -(1/4) ∧ reference.1-5/4 = 1/4 ∧
    |(endpoint.1-5/4)-(reference.1-5/4)| = 1/2 := by
  dsimp only
  refine ⟨LipschitzWith.const _, LipschitzWith.id, LipschitzWith.prod_fst, ?_⟩
  norm_num [averageTwo, Window.bound, Prod.dist_eq, Real.dist_eq]

def bump (t : ℝ) := 4*t*(1-t)
def grazing (ε t : ℝ) := -(t-1/2)^2+ε*bump t

theorem bump_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : bump t ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  · unfold bump
    nlinarith only [sq_nonneg (2*t-1)]

theorem grazing_endpoints (ε : ℝ) : grazing ε 0 = -1/4 ∧ grazing ε 1 = -1/4 := by
  norm_num [grazing,bump]

theorem grazing_tube (ε : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (two (grazing ε t)) (two (grazing 0 t)) ≤ |ε| := by
  rw [two_dist,show grazing ε t-grazing 0 t = ε*bump t by simp [grazing],abs_mul,
    abs_of_nonneg (bump_range ht).1]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (bump_range ht).2 (abs_nonneg ε)

theorem grazing_positive {ε t : ℝ} (hε : |ε| ≤ 1/8) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < (two (grazing ε t)).1 ∧ 0 < (two (grazing ε t)).2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hε
  have bounds := bump_range ht
  have h : grazing ε t = -1/4+(1/4+ε)*bump t := by unfold grazing bump; ring
  have low := mul_nonneg (show 0 ≤ 1/4+ε by linarith) bounds.1
  have high := mul_le_mul_of_nonneg_left bounds.2 (show 0 ≤ 1/4+ε by linarith)
  change 0 < 1+grazing ε t ∧ 0 < 1-grazing ε t
  rw [h]
  constructor <;> linarith

theorem grazing_nominal : IsFirstReach (grazing 0) 0 (1/2) := by
  refine ⟨by norm_num,by norm_num [grazing],?_⟩
  intro t ht
  simpa [grazing] using sq_pos_of_ne_zero (show t-1/2 ≠ 0 by linarith [ht.2])

private theorem grazing_form (ε t : ℝ) : grazing ε t = ε-(1+4*ε)*(t-1/2)^2 := by
  unfold grazing bump
  ring

theorem grazing_absent {ε : ℝ} (he : 0 < ε) (small : ε ≤ 1/8) (t : ℝ) : grazing (-ε) t < 0 := by
  rw [grazing_form]
  have h := mul_nonneg (show 0 ≤ 1+4*(-ε) by linarith) (sq_nonneg (t-1/2))
  linarith

theorem grazing_upper_first {ε : ℝ} (he : 0 < ε) :
    IsFirstReach (grazing ε) 0 (1/2 - Real.sqrt (ε/(1+4*ε))) := by
  let r := Real.sqrt (ε/(1+4*ε))
  have d : 0 < 1+4*ε := by linarith
  have hsq : (1+4*ε)*r^2 = ε := by
    rw [show r^2 = ε/(1+4*ε) from Real.sq_sqrt (div_nonneg he.le d.le)]
    field_simp
  have range : r < 1/2 := (Real.sqrt_lt' (by norm_num)).mpr
    ((div_lt_iff₀ d).mpr (by linarith))
  refine ⟨by change 0 ≤ 1/2-r; linarith,?_,?_⟩
  · change 0 ≤ grazing ε (1/2-r)
    rw [grazing_form,show 1/2-r-1/2 = -r by ring,neg_sq,hsq,sub_self]
  · intro t ht
    have earlier : t < 1/2-r := ht.2
    have less : r < 1/2-t := by linarith
    have sqr := sq_lt_sq' (by linarith [show 0 ≤ r from Real.sqrt_nonneg _]) less
    rw [grazing_form]
    nlinarith only [mul_lt_mul_of_pos_left sqr d,hsq]

theorem grazing_rational :
    IsFirstReach (grazing (1/96)) 0 (2/5) ∧ grazing (1/96) (3/5) = 0 := by
  refine ⟨?_,by norm_num [grazing,bump]⟩
  have h := grazing_upper_first (by norm_num : 0 < (1/96:ℝ))
  have radius : Real.sqrt ((1/96:ℝ)/(1+4*(1/96))) = 1/10 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  rw [radius,show (1/2:ℝ)-1/10=2/5 by norm_num] at h
  exact h

/-- At every positive resolution an absent and a touching physical history have equal
endpoints, positive components, total two, and uniformly closer states than the tolerance. -/
theorem arbitrarily_close_grazing {tol : ℝ} (htol : 0 < tol) :
    ∃ ε : ℝ, 0 < ε ∧ IsFirstReach (grazing 0) 0 (1/2) ∧ (∀ t, grazing (-ε) t < 0) ∧
      (∀ t ∈ ({0,1} : Set ℝ), two (grazing (-ε) t) = two (grazing 0 t)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, dist (two (grazing (-ε) t)) (two (grazing 0 t)) < tol ∧
        ∀ s ∈ ({-ε,0} : Set ℝ), 0 < (two (grazing s t)).1 ∧ 0 < (two (grazing s t)).2 ∧
          (two (grazing s t)).1+(two (grazing s t)).2 = 2 := by
  let ε := min (tol/2) (1/8)
  have hp : 0 < ε := lt_min (by linarith) (by norm_num)
  have hcap : ε ≤ 1/8 := min_le_right _ _
  refine ⟨ε,hp,grazing_nominal,grazing_absent hp hcap,?_,?_⟩
  · intro t ht
    rcases ht with h|h
    · rw [h,(grazing_endpoints _).1,(grazing_endpoints _).1]
    · rw [Set.mem_singleton_iff.mp h,(grazing_endpoints _).2,(grazing_endpoints _).2]
  · intro t ht
    have close := grazing_tube (-ε) ht
    rw [abs_neg,abs_of_pos hp] at close
    refine ⟨close.trans_lt ((min_le_left _ _).trans_lt (by linarith)),?_⟩
    intro s hs
    have hs' : |s| ≤ 1/8 := by
      rcases hs with h|h
      · rw [h,abs_neg,abs_of_pos hp]; exact hcap
      · rw [Set.mem_singleton_iff.mp h,abs_zero]; norm_num
    exact ⟨(grazing_positive hs' ht).1,(grazing_positive hs' ht).2,(two_state _).1⟩

/-- Two true crossings use opposite perturbations of a common affine guard. -/
def tilted (σ t : ℝ) := t-1/2+σ*bump t

theorem controls_smooth (σ : ℝ) : ContDiff ℝ ⊤ (grazing σ) ∧ ContDiff ℝ ⊤ (tilted σ) := by
  unfold grazing tilted bump
  constructor <;> fun_prop

private theorem factor_bound {σ s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hσ : |σ| ≤ 5/99) : 79/99 ≤ 1+4*σ*(1-s-t) ∧ 1+4*σ*(1-s-t) ≤ 119/99 := by
  have hl : |1-s-t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.2],by linarith [hs.1,ht.1]⟩
  have coeff : |4*σ*(1-s-t)| ≤ 20/99 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : 0 < (4:ℝ))]
    calc
      _ ≤ (4*(5/99:ℝ))*1 := mul_le_mul (mul_le_mul_of_nonneg_left hσ (by norm_num))
        hl (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hh := abs_le.mp coeff
  constructor <;> linarith [hh.1,hh.2]

theorem tilted_slope {σ s t : ℝ} (hσ : |σ| ≤ 5/99)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (order : s ≤ t) :
    (79/99)*(t-s) ≤ tilted σ t-tilted σ s ∧ tilted σ t-tilted σ s ≤ (119/99)*(t-s) := by
  have identity : tilted σ t-tilted σ s = (1+4*σ*(1-s-t))*(t-s) := by unfold tilted bump; ring
  rw [identity]
  exact ⟨mul_le_mul_of_nonneg_right (factor_bound hs ht hσ).1 (sub_nonneg.mpr order),
         mul_le_mul_of_nonneg_right (factor_bound hs ht hσ).2 (sub_nonneg.mpr order)⟩

/-- The interval also bounds the actual derivative of each possible guard. -/
theorem tilted_derivative {σ t : ℝ} (hσ : |σ| ≤ 5/99) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (tilted σ) (1+4*σ*(1-2*t)) t ∧ 1+4*σ*(1-2*t) ∈ Icc (79/99:ℝ) (119/99) := by
  constructor
  · have idt := hasDerivAt_id t
    have b := (idt.const_mul 4).mul ((hasDerivAt_const t (1:ℝ)).sub idt)
    convert! (idt.sub_const (1/2)).add (b.const_mul σ) using 1
    simp
    ring
  · rw [Set.mem_Icc,show 1-2*t = 1-t-t by ring]
    exact factor_bound ht ht hσ

private theorem tilted_first {σ r : ℝ} (hσ : |σ| ≤ 5/99)
    (hr : r ∈ Icc (0:ℝ) 1) (root : tilted σ r = 0) : IsFirstReach (tilted σ) 0 r := by
  refine ⟨hr.1,root.ge,?_⟩
  intro t ht
  have earlier := (tilted_slope hσ (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.le.trans hr.2⟩) hr ht.2.le).1
  have gap := mul_pos (by norm_num : 0 < (79/99:ℝ)) (sub_pos.mpr ht.2)
  linarith

/-- The chosen label receives the earlier crossing. The other label receives its reflection. -/
def swapped (world label : Bool) : ℝ → ℝ := tilted (if label = world then 5/99 else -(5/99))
def rootTime (world label : Bool) : ℝ := if label = world then 9/20 else 11/20

theorem swapped_roots (world label : Bool) :
    IsFirstReach (swapped world label) 0 (rootTime world label) := by
  by_cases who : label = world
  · simp only [swapped,rootTime,if_pos who]
    exact tilted_first (by norm_num) ⟨by norm_num,by norm_num⟩ (by norm_num [tilted,bump])
  · simp only [swapped,rootTime,if_neg who]
    exact tilted_first (by norm_num) ⟨by norm_num,by norm_num⟩ (by norm_num [tilted,bump])

/-- Both labels share the same pointwise marginal tube and the same uniform positive
derivative floor, in both physical histories. -/
theorem swapped_tube_and_slope (world label : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |swapped world label t-(t-1/2)| ≤ 5/99 ∧
      deriv (swapped world label) t ∈ Icc (79/99:ℝ) (119/99) := by
  let σ : ℝ := if label=world then 5/99 else -(5/99)
  have hσ : |σ| ≤ 5/99 := by dsimp [σ]; split <;> norm_num
  change |tilted σ t-(t-1/2)| ≤ _ ∧ deriv (tilted σ) t ∈ _
  constructor
  · rw [show tilted σ t-(t-1/2) = σ*bump t by unfold tilted; ring,abs_mul,abs_of_nonneg (bump_range ht).1]
    simpa only [mul_one] using mul_le_mul hσ (bump_range ht).2 (bump_range ht).1 (by norm_num)
  · rw [(tilted_derivative hσ ht).1.deriv]
    exact (tilted_derivative hσ ht).2

/-- Both labels have the same two realizable marginal first times. -/
theorem identical_root_marginals (label : Bool) :
    Set.range (fun world => rootTime world label) = ({9/20,11/20} : Set ℝ) := by
  ext t
  constructor
  · rintro ⟨world,rfl⟩
    by_cases h : label = world <;> simp [rootTime,h]
  · rintro (h|h)
    · exact ⟨label,by rw [h]; simp [rootTime]⟩
    · refine ⟨!label,?_⟩
      rw [Set.mem_singleton_iff.mp h]
      cases label <;> norm_num [rootTime]

/-- The complete first set is a singleton, and the label changes when the same marginals
are swapped. The physical first time remains exactly 9/20. -/
theorem swapped_first_set (world : Bool) :
    IsLeast {t | t ∈ Icc (0:ℝ) 1 ∧ ∃ i, 0 ≤ swapped world i t} (9/20) ∧
    {i | 0 ≤ swapped world i (9/20)} = ({world} : Set Bool) := by
  have self : 0 ≤ swapped world world (9/20) := by
    simpa [rootTime] using (swapped_roots world world).nonnegative
  constructor
  · refine ⟨⟨⟨by norm_num,by norm_num⟩,world,self⟩,?_⟩
    rintro t ⟨ht,i,hit⟩
    by_contra! early
    have before : t < rootTime world i := by unfold rootTime; split <;> linarith
    exact ((swapped_roots world i).earlier t ⟨ht.1,before⟩).not_ge hit
  · ext i
    change 0 ≤ swapped world i (9/20) ↔ i = world
    constructor
    · intro reached
      by_contra who
      exact ((swapped_roots world i).earlier (9/20) ⟨by norm_num,by simp [rootTime,who]; norm_num⟩).not_ge reached
    · rintro rfl
      exact self

/-- Positive conserved physical states for the two-label worlds. -/
def six (world : Bool) (t : ℝ) : ℝ × ℝ × ℝ :=
  let x := swapped world false t
  let y := swapped world true t
  (2+x,2+y,2-(x+y))

theorem swapped_state (world : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let v := six world t
    0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧ v.1+v.2.1+v.2.2 = 6 ∧
      v.1-2 = swapped world false t ∧ v.2.1-2 = swapped world true t := by
  have range (b : Bool) : -1/2 ≤ swapped world b t ∧ swapped world b t ≤ 1/2 := by
    let σ : ℝ := if b = world then 5/99 else -(5/99)
    have hσ : |σ| ≤ 5/99 := by dsimp [σ]; split <;> norm_num
    have lo := (tilted_slope hσ (show (0:ℝ) ∈ Icc 0 1 by norm_num) ht ht.1).1
    have hi := (tilted_slope hσ ht (show (1:ℝ) ∈ Icc 0 1 by norm_num) ht.2).1
    change -1/2 ≤ tilted σ t ∧ tilted σ t ≤ 1/2
    have z : tilted σ 0 = -1/2 := by norm_num [tilted,bump]
    have o : tilted σ 1 = 1/2 := by norm_num [tilted,bump]
    rw [z] at lo
    rw [o] at hi
    constructor <;> linarith [ht.1,ht.2]
  dsimp only [six]
  obtain ⟨l,r⟩ := range false
  obtain ⟨l',r'⟩ := range true
  exact ⟨by linarith,by linarith,by linarith,by ring,by ring,by ring⟩

theorem continuous_states (ε : ℝ) (world : Bool) :
    Continuous (fun t => two (grazing ε t)) ∧ Continuous (six world) := by
  unfold two grazing six swapped tilted bump
  constructor <;> fun_prop

theorem swapped_endpoints (a b : Bool) : six a 0 = six b 0 ∧ six a 1 = six b 1 := by
  norm_num [six,swapped,tilted,bump]

/-- The observations pause through 1/3 and then follow the two swapped crossings. -/
def prefixClock (t : ℝ) : ℝ := max 0 ((3*t-1)/2)

private theorem prefixClock_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    prefixClock t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (by linarith [ht.2])⟩

abbrev PhysicalWorldState := (ℝ × ℝ × ℝ) × (ℝ × ℝ)

/-- The final two positive coordinates have fixed sum two and retain the world identity
even on the interval where both observed coordinates agree. -/
def physicalWorld (world : Bool) (t : ℝ) : PhysicalWorldState :=
  (six world (prefixClock t), if world then (5/4,3/4) else (3/4,5/4))

def worldGuard (x : ℝ → PhysicalWorldState) (label : Bool) (t : ℝ) : ℝ :=
  (if label then (x t).1.2.1 else (x t).1.1) - 2

theorem physicalWorld_continuous (world : Bool) : Continuous (physicalWorld world) := by
  apply Continuous.prodMk
  · exact ((continuous_states 0 world).2).comp (by unfold prefixClock; fun_prop)
  · exact continuous_const

theorem physicalWorld_conserved (world : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let v := physicalWorld world t
    0 < v.1.1 ∧ 0 < v.1.2.1 ∧ 0 < v.1.2.2 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧
    v.1.1 + v.1.2.1 + v.1.2.2 + v.2.1 + v.2.2 = 8 := by
  obtain ⟨hx,hy,hz,total,_⟩ := swapped_state world (prefixClock_mem ht)
  refine ⟨hx,hy,hz,?_,?_,?_⟩
  · cases world <;> norm_num [physicalWorld]
  · cases world <;> norm_num [physicalWorld]
  · dsimp only [physicalWorld]
    rw [total]
    cases world <;> norm_num

private theorem worldGuard_eq (world label : Bool) (t : ℝ) :
    worldGuard (physicalWorld world) label t = swapped world label (prefixClock t) := by
  cases label <;> simp [worldGuard, physicalWorld, six]

theorem physicalWorld_distinct (t : ℝ) : physicalWorld true t ≠ physicalWorld false t := by
  intro equal
  have e := congrArg (fun v : PhysicalWorldState => v.2.1) equal
  norm_num [physicalWorld] at e

theorem worldGuard_closed_prefix (world label : Bool) {t : ℝ} (ht : t ≤ 1/3) :
    worldGuard (physicalWorld world) label t = -(1/2) := by
  rw [worldGuard_eq, prefixClock, max_eq_left (by linarith)]
  norm_num [swapped, tilted, bump]

theorem physicalWorld_firstSet (world : Bool) :
    RemeshContact.IsFirstSet (worldGuard (physicalWorld world)) {world} (19/30) := by
  have clock : prefixClock (19/30) = 9/20 := by norm_num [prefixClock]
  refine ⟨⟨world, mem_singleton _⟩, by norm_num, ?_, ?_, ?_⟩
  · intro i t ht
    rw [worldGuard_eq]
    have early : prefixClock t < 9/20 := max_lt (by norm_num) (by linarith [ht.2])
    apply (swapped_roots world i).earlier
    exact ⟨le_max_left _ _, early.trans_le (by unfold rootTime; split <;> norm_num)⟩
  · intro i hi
    obtain rfl : i = world := hi
    norm_num [worldGuard_eq, clock, swapped, tilted, bump]
  · intro i hi
    rw [worldGuard_eq, clock]
    exact (swapped_roots world i).earlier _ ⟨by norm_num, by
      rw [rootTime, if_neg (show i ≠ world from hi)]; norm_num⟩

/-- Two continuous total-six trajectories have the same complete physical state and both guards
through the closed cut. Their subsequent singleton first sets and states at contact distinguish
the full trajectories, even though evaluating either trajectory at the initial time agrees. -/
theorem same_closed_prefix_distinct_futures :
    let path (world : Bool) (t : ℝ) := six world (prefixClock t)
    let read (label : Bool) (v : ℝ × ℝ × ℝ) := (if label then v.2.1 else v.1) - 2
    (∀ world, Continuous (path world) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, let v := path world t
        0 < v.1 ∧ 0 < v.2.1 ∧ 0 < v.2.2 ∧ v.1 + v.2.1 + v.2.2 = 6) ∧
      RemeshContact.IsFirstSet (fun label t => read label (path world t)) {world} (19/30)) ∧
    (∀ t ∈ Icc (0 : ℝ) (1/3), path false t = path true t ∧
      ∀ label, read label (path false t) = -(1/2) ∧ read label (path true t) = -(1/2)) ∧
    path false (19/30) ≠ path true (19/30) ∧ path false ≠ path true := by
  dsimp only
  have distinct : six false (prefixClock (19/30)) ≠ six true (prefixClock (19/30)) := by
    intro equal
    have hit := (physicalWorld_firstSet false).contact false (mem_singleton _)
    have below := (physicalWorld_firstSet true).excluded false (by decide)
    change (six false (prefixClock (19/30))).1 - 2 = 0 at hit
    change (six true (prefixClock (19/30))).1 - 2 < 0 at below
    exact below.ne (equal ▸ hit)
  refine ⟨?_, ?_, distinct, fun h => distinct (congrFun h (19/30))⟩
  · intro world
    refine ⟨(physicalWorld_continuous world).fst, ?_, physicalWorld_firstSet world⟩
    intro t ht
    obtain ⟨hx, hy, hz, total, _⟩ := swapped_state world (prefixClock_mem ht)
    exact ⟨hx, hy, hz, total⟩
  · intro t ht
    have zero : prefixClock t = 0 := max_eq_left (by linarith [ht.2])
    refine ⟨?_, fun i => ⟨worldGuard_closed_prefix false i ht.2, worldGuard_closed_prefix true i ht.2⟩⟩
    rw [zero]
    exact (swapped_endpoints false true).1

private def worldFamily (H : ℝ) (worlds : Set Bool) (w : Bool) (hw : w ∈ worlds) :
    RemeshContact.Family (ℝ → PhysicalWorldState) Bool H where
  members := physicalWorld '' worlds
  reference := physicalWorld w
  reference_mem := mem_image_of_mem _ hw
  guard := worldGuard
  continuous x hx i := by
    obtain ⟨v,_,rfl⟩ := hx
    have cont := physicalWorld_continuous v
    cases i
    · exact (cont.fst.fst.sub continuous_const).continuousOn
    · exact (cont.fst.snd.fst.sub continuous_const).continuousOn
  initial x hx i := by
    obtain ⟨v,_,rfl⟩ := hx
    rw [worldGuard_closed_prefix v i (by norm_num : (0:ℝ) ≤ 1/3)]
    norm_num

/-- A constant map to the prior reference satisfies reference preservation under the map,
mapped retention and equality of all observed guards throughout the closed prefix. Both
families also satisfy ordinary member inclusion. Their designated physical histories are
distinct at every time and reach different singleton first sets after the cut. -/
theorem guard_agreement_can_drop_reference :
    let cut : ℝ := 1/3
    let prior := worldFamily cut univ false (mem_univ _)
    let next := worldFamily 1 {true} true (mem_singleton _)
    let oldMap : (ℝ → PhysicalWorldState) → (ℝ → PhysicalWorldState) := fun _ => prior.reference
    cut ∈ Icc (0:ℝ) 1 ∧ next.members ⊆ prior.members ∧
    oldMap next.reference = prior.reference ∧
    (∀ x ∈ next.members, oldMap x ∈ prior.members ∧
      ∀ i, ∀ t ∈ Icc 0 cut, next.guard x i t = prior.guard (oldMap x) i t) ∧
    (∀ i, ∀ t ∈ Icc 0 cut, prior.guard prior.reference i t = -(1/2) ∧
      next.guard next.reference i t = -(1/2)) ∧
    (∀ t, next.reference t ≠ prior.reference t) ∧
    RemeshContact.IsFirstSet (worldGuard prior.reference) {false} (19/30) ∧
    RemeshContact.IsFirstSet (worldGuard next.reference) {true} (19/30) ∧
    IsEmpty (RemeshContact.PrefixTransfer prior next) := by
  dsimp only
  refine ⟨by norm_num, Set.image_mono (Set.subset_univ _), rfl, ?_, ?_, physicalWorld_distinct,
    physicalWorld_firstSet false, physicalWorld_firstSet true, ⟨?_⟩⟩
  · intro x hx
    obtain ⟨v,_,rfl⟩ := hx
    refine ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
    intro i t ht
    exact (worldGuard_closed_prefix v i ht.2).trans (worldGuard_closed_prefix false i ht.2).symm
  · intro i t ht
    exact ⟨worldGuard_closed_prefix false i ht.2, worldGuard_closed_prefix true i ht.2⟩
  · intro transfer
    exact physicalWorld_distinct 0 (congrFun transfer.reference_eq 0)

/-- A small conservative remesh at the inclusive grazing endpoint can have a strictly
negative reading while the physical state at that same time is exactly on the guard. -/
theorem open_seam {δ : ℝ} (hδ : 0 < δ) :
    (∀ t ∈ Ico (0:ℝ) (1/2), grazing 0 t < 0) ∧ grazing 0 (1/2) = 0 ∧
    (two (-δ)).1-1 < 0 ∧ dist (two (-δ)) (two (grazing 0 (1/2))) = δ ∧
    (two (-δ)).1+(two (-δ)).2 = 2 := by
  have zero : grazing 0 (1/2) = 0 := by norm_num [grazing]
  refine ⟨grazing_nominal.earlier,zero,?_,?_,(two_state _).1⟩
  · rw [(two_state _).2]; linarith
  · rw [zero,two_dist,sub_zero,abs_neg,abs_of_pos hδ]


/-- The whole perturbation has a uniform bound at every derivative order.
After the second derivative the difference vanishes identically. -/
theorem grazing_jets (ε : ℝ) :
    let f := fun t => grazing ε t - grazing 0 t
    (∀ n : ℕ, iteratedDeriv (n+3) f = 0) ∧
    ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1, |iteratedDeriv n f t| ≤ 8*|ε| := by
  let f := fun t => grazing ε t-grazing 0 t
  have red : f = fun t => ε*bump t := by funext t; simp [f,grazing]
  have one : deriv f = fun t => 4*ε*(1-2*t) := by
    funext t
    rw [red]
    have idt := hasDerivAt_id t
    have h := ((idt.const_mul 4).mul ((hasDerivAt_const t (1:ℝ)).sub idt)).const_mul ε
    change deriv (fun t => ε*(4*t*(1-t))) t = _
    convert! h.deriv using 1
    simp
    ring
  have twoD : iteratedDeriv 2 f = fun _ => -8*ε := by
    rw [show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,one]
    funext t
    have d := ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).const_mul 2)).const_mul (4*ε)
    convert! d.deriv using 1
    simp
    ring
  have later (n : ℕ) : iteratedDeriv (n+3) f = 0 := by
    induction n with
    | zero =>
      change iteratedDeriv (2+1) f = _
      rw [iteratedDeriv_succ,twoD]
      funext t
      exact deriv_const t _
    | succ n ih =>
      change iteratedDeriv ((n+3)+1) f = _
      rw [iteratedDeriv_succ,ih]
      funext t
      exact deriv_const t _
  refine ⟨later,?_⟩
  rintro (_|(_|(_|n))) t ht
  · change |iteratedDeriv 0 f t| ≤ _
    rw [iteratedDeriv_zero,red,abs_mul,abs_of_nonneg (bump_range ht).1]
    have u := mul_le_mul_of_nonneg_left (bump_range ht).2 (abs_nonneg ε)
    linarith [abs_nonneg ε]
  · change |iteratedDeriv 1 f t| ≤ _
    rw [iteratedDeriv_one,one,abs_mul,abs_mul,abs_of_pos (by norm_num : 0 < (4:ℝ))]
    have mid : |1-2*t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have u := mul_le_mul_of_nonneg_left mid (show 0 ≤ 4*|ε| by positivity)
    linarith [abs_nonneg ε]
  · change |iteratedDeriv 2 f t| ≤ _
    rw [twoD,abs_mul]
    norm_num
  · change |iteratedDeriv (n+3) f t| ≤ _
    rw [later]
    simp [abs_nonneg]

def offset (σ t : ℝ) := t-1/2+σ

theorem offset_first {σ : ℝ} (hs : |σ| < 1/2) : IsFirstReach (offset σ) 0 (1/2-σ) := by
  obtain ⟨lower,upper⟩ := abs_lt.mp hs
  refine ⟨by linarith,by simp [offset],?_⟩
  intro t ht
  unfold offset
  linarith [ht.2]

/-- Any common bracket that retains these two physical roots pays their separation.
This is a realizable floor even if both affine functions are evaluated exactly. -/
theorem persistent_floor {ε lo hi : ℝ} (positive : 0 < ε) (small : ε < 1/2)
    (universal : ∀ σ ∈ ({ε,-ε} : Set ℝ), ∀ t, IsFirstReach (offset σ) 0 t → t ∈ Icc lo hi) :
    2*ε ≤ hi-lo := by
  have h1 := universal ε (by simp) _ (offset_first (by rwa [abs_of_pos positive]))
  have h2 := universal (-ε) (by simp) _ (offset_first (by rwa [abs_neg,abs_of_pos positive]))
  linarith [h1.1,h2.2]


/-- Cell-average inventory and the corresponding volume-weighted error on two cells. -/
def inventory (h : ℝ) (x : ℝ × ℝ) := h*x.1+(1-h)*x.2
def volumeError (h : ℝ) (x y : ℝ × ℝ) := h*|x.1-y.1| + (1-h)*|x.2-y.2|

/-- A fixed positive local change defeats every proposed mesh-independent Lipschitz gain
from the volume-weighted error. Both states have the same positive inventory. -/
theorem tiny_cell (G : ℝ≥0) :
    ∃ h ∈ Ioo (0:ℝ) 1, ∃ x : ℝ × ℝ, 0 < x.1 ∧ 0 < x.2 ∧
      inventory h x = inventory h (1,1) ∧ volumeError h x (1,1) = h/2 ∧
      |x.1-1| = 1/4 ∧ G*volumeError h x (1,1) < |x.1-1| := by
  let h : ℝ := 1/(4*((G:ℝ)+1))
  have denom : 0 < 4*((G:ℝ)+1) := by positivity
  have hp : 0 < h := div_pos one_pos denom
  have small : h ≤ 1/4 := (div_le_iff₀ denom).mpr (by linarith [G.coe_nonneg])
  have keep : 0 < 1-h := by linarith
  have exactWidth : h*(4*((G:ℝ)+1)) = 1 := by dsimp [h]; field_simp
  let adjust := h/(4*(1-h))
  have apos : 0 < adjust := div_pos hp (by positivity)
  have bound : adjust < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have bal : (1-h)*adjust = h/4 := by dsimp [adjust]; field_simp
  let x : ℝ × ℝ := (1+1/4,1-adjust)
  have observed : |x.1-1| = 1/4 := by norm_num [x]
  have volume : volumeError h x (1,1) = h/2 := by
    change h*|x.1-1| + (1-h)*|(1-adjust)-1| = _
    rw [observed,show 1-adjust-1 = -adjust by ring,abs_neg,abs_of_pos apos,bal]
    ring
  refine ⟨h,⟨hp,by linarith⟩,x,by norm_num [x],sub_pos.mpr bound,?_,volume,observed,?_⟩
  · change h*(1+1/4) + (1-h)*(1-adjust) = h*1+(1-h)*1
    linear_combination -bal
  · rw [volume,observed]
    nlinarith only [exactWidth,hp]


end
end Navier.Endpoint.RemeshContactControls
