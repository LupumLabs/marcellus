import Max.Field.Port
import Max.Field.Yee

/-! Exact incidence of a signed winding in quarter turns. -/

namespace Max.Field.Winding

open Aeneas Aeneas.Std Result WP
open MaxFieldPortSource.field.antenna

set_option autoImplicit false

def share (holes : Usize) : ℤ := if holes.val = 0 then 4 else if holes.val = 1 then 2 else 1

theorem share_exact (holes : Usize) (h : holes.val ≤ 2) :
    ∃ q, quarter_share holes = ok q ∧ q.val = share holes := by
  have cases : holes = 0#usize ∨ holes = 1#usize ∨ holes = 2#usize := by
    simp only [UScalar.eq_equiv]
    change holes.val = 0 ∨ holes.val = 1 ∨ holes.val = 2
    omega
  rcases cases with rfl | rfl | rfl
  · exact ⟨4#i32, rfl, rfl⟩
  · exact ⟨2#i32, rfl, rfl⟩
  · exact ⟨1#i32, rfl, rfl⟩

private theorem term_bound (count : I16) (holes : Usize) :
    |count.val * share holes| ≤ 131072 := by
  have limits : -32768 ≤ count.val ∧ count.val ≤ 32767 := by scalar_tac
  rw [abs_le]
  unfold share
  split_ifs <;> omega

def Stores (net : Slice I32) (f : Usize → ℤ) : Prop :=
  ∀ i : Usize, ∀ h : i.val < net.length, (net[i]'h).val = f i

variable {net : Slice I32} {f : Usize → ℤ}

private theorem put (store : Stores net f) (i : Usize) (n : I32) (d : ℤ)
    (value : n.val = f i + d) :
    Stores (net.set i n) (fun k => f k + if i = k then d else 0) := by
  intro k hk
  dsimp only
  by_cases h : i = k
  · subst k
    rw [Slice.getElem_Usize_set_eq net i i n hk rfl, if_pos rfl, value]
  · have ne := mt (UScalar.eq_equiv i k).mpr h
    rw [Slice.getElem_Usize_set_ne net i k n hk ne, store k, if_neg h, add_zero]

/-- The second read observes the first write, including when both indices coincide. -/
theorem record_exact (store : Stores net f) (small : ∀ k, |f k| ≤ 786432)
    (a b : Usize) (ha : a.val < net.length) (hb : b.val < net.length)
    (count : I16) (holes : Usize) (h : holes.val ≤ 2) :
    ∃ q flow out, quarter_share holes = ok q ∧ record_turn net a b count q = ok (flow, out) ∧
      flow.val = count.val * share holes ∧ out.length = net.length ∧
      Stores out (fun k => f k + ((if a = k then flow.val else 0) -
        (if b = k then flow.val else 0))) := by
  obtain ⟨q, shares, eq⟩ := share_exact holes h
  let wide := core.convert.num.FromI32I16.from count
  have wide_eq : wide.val = count.val := core.convert.num.FromI32I16.from_val_eq count
  have bd := abs_le.mp (term_bound count holes)
  obtain ⟨flow, mul, val⟩ := spec_imp_exists (I32.mul_spec (x := wide) (y := q)
    (by rw [I32.min_eq, wide_eq, eq]; omega) (by rw [I32.max_eq, wide_eq, eq]; omega))
  rw [wide_eq, eq] at val
  obtain ⟨x, read, rfl⟩ := spec_imp_exists (Slice.index_usize_spec net a ha)
  have lo := abs_le.mp (small a)
  have ax : (net.val[a.val]).val = f a := store a ha
  obtain ⟨u, add, uv⟩ := spec_imp_exists (I32.add_spec (x := net.val[a.val]) (y := flow)
    (by rw [I32.min_eq]; omega) (by rw [I32.max_eq]; omega))
  obtain ⟨mid, write, rfl⟩ := spec_imp_exists (Slice.update_spec net a u ha)
  have upd := put store a u flow.val (by rw [uv, ax])
  have bm : b.val < (net.set a u).length := by rwa [Slice.set_length]
  obtain ⟨y, next, rfl⟩ := spec_imp_exists (Slice.index_usize_spec (net.set a u) b bm)
  have hi := abs_le.mp (small b)
  have byv : ((net.set a u).val[b.val]).val = f b + if a = b then flow.val else 0 := upd b bm
  obtain ⟨v, sub, vv⟩ := spec_imp_exists
    (I32.sub_spec (x := (net.set a u).val[b.val]) (y := flow)
      (by rw [I32.min_eq, byv]; split_ifs <;> omega)
      (by rw [I32.max_eq, byv]; split_ifs <;> omega))
  obtain ⟨out, last, rfl⟩ := spec_imp_exists (Slice.update_spec (net.set a u) b v bm)
  refine ⟨q, flow, (net.set a u).set b v, shares, ?_, val, by rw [Slice.set_length, Slice.set_length], ?_⟩
  · simp only [record_turn, lift, bind_tc_ok, show core.convert.num.FromI32I16.from count = wide
      from rfl, mul, read, add, write, next, sub, last]
  · have done := put upd b v (-flow.val) (by rw [vv, byv, sub_eq_add_neg])
    intro k hk
    rw [done k]
    dsimp only
    split_ifs <;> omega

theorem checked (store : Stores net f) (i : Usize) (h : i.val < net.length) :
    imbalance net i = ok none ↔ f i = 0 := by
  obtain ⟨x, read, rfl⟩ := spec_imp_exists (Slice.index_usize_spec net i h)
  have z : net.val[i.val] = 0#i32 ↔ f i = 0 :=
    (IScalar.eq_equiv _ _).trans (by rw [← store i h]; rfl)
  simp [imbalance, read, z]

/-- The sampled edges, independent of the order of the sparse rows.
Distinct vertices need distinct slots only where an endpoint occurs. -/
structure Edges (E : Type) where
  grid : Flux.Grid
  axis : E → Usize
  start : E → Flux.Site
  slot : Flux.Site → Usize
  count : E → I16
  holes : E → Usize
  transverse : ∀ e, (holes e).val ≤ 2
  cartesian : ∀ e, Yee.Cartesian (axis e)
  inside : ∀ e, start e (axis e) < (grid (axis e)).cells.val
  unique : Function.Injective (fun e => (axis e, start e))
  layout : Set.InjOn slot (Set.range start ∪ Set.range (fun e => Flux.step grid (axis e) (start e)))

variable {E : Type} (w : Edges E)

def low (e : E) := w.slot (w.start e)
def high (e : E) := w.slot (Flux.step w.grid (w.axis e) (w.start e))
def flow (e : E) := (w.count e).val * share (w.holes e)

/-- The destination uses the captured wrap at the upper side of the cell. -/
theorem endpoint (e : E) (j : Usize) (site : j.val = w.start e (w.axis e)) :
    let a := w.axis e
    ∃ i, MaxFieldBoundarySource.field.grid.boundary.upper (w.grid a).ends
      (w.grid a).cells j = ok i ∧ w.slot (Function.update (w.start e) a i.val) = high w e := by
  obtain ⟨i, run, v⟩ := Boundary.upper_exact (w.grid (w.axis e)).ends
    (w.grid (w.axis e)).cells j (by rw [site]; exact w.inside e)
  exact ⟨i, run, by rw [v, site]; rfl⟩

private theorem low_unique : Function.Injective (fun e => (w.axis e, low w e)) := by
  intro a b h
  obtain ⟨axis, same⟩ := Prod.mk.inj h
  exact w.unique (Prod.ext axis (w.layout (.inl ⟨a, rfl⟩) (.inl ⟨b, rfl⟩) same))

/-- The last cell wraps to zero only on a periodic axis. -/
private theorem step_inj (g : Flux.Grid) (a : Usize) (s t : Flux.Site)
    (h : Flux.step g a s = Flux.step g a t) : s = t := by
  funext i
  have same := congrFun h i
  by_cases hi : i = a
  · subst i
    simp only [Flux.step, Function.update_self] at same
    cases ends : (g a).ends <;> simp only [Boundary.top, ends] at same <;>
      (try split_ifs at same) <;> omega
  · simpa [Flux.step, hi] using same

private theorem high_unique : Function.Injective (fun e => (w.axis e, high w e)) := by
  intro a b h
  obtain ⟨axis, same⟩ := Prod.mk.inj h
  have eq := w.layout (.inr ⟨a, rfl⟩) (.inr ⟨b, rfl⟩) same
  dsimp only at eq
  rw [axis] at eq
  exact w.unique (Prod.ext axis (step_inj w.grid (w.axis b) _ _ eq))

def balance (s : Finset E) (k : Usize) : ℤ :=
  ∑ e ∈ s, ((if low w e = k then flow w e else 0) -
    (if high w e = k then flow w e else 0))

private theorem side_bound (s : Finset E) (k : Usize) (side : E → Usize)
    (inj : Function.Injective (fun e => (w.axis e, side e))) :
    |∑ e ∈ s, if side e = k then flow w e else 0| ≤ 393216 := by
  let incident := s.filter (fun e => side e = k)
  have size : incident.card ≤ 3 := by
    apply le_trans _ (Finset.card_le_three (a := 0#usize) (b := 1#usize) (c := 2#usize))
    apply Finset.card_le_card_of_injOn w.axis
    · intro e _
      simpa [Yee.Cartesian] using w.cartesian e
    · intro a ha b hb same
      exact inj (Prod.ext same ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ e ∈ incident, |flow w e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ incident, (131072 : ℤ) := Finset.sum_le_sum fun e _ =>
      term_bound (w.count e) (w.holes e)
    _ ≤ 393216 := by rw [Finset.sum_const, nsmul_eq_mul]; omega

theorem bounded (s : Finset E) (k : Usize) : |balance w s k| ≤ 786432 := by
  have lo := abs_le.mp (side_bound w s k _ (low_unique w))
  have hi := abs_le.mp (side_bound w s k _ (high_unique w))
  rw [balance, Finset.sum_sub_distrib, abs_le]
  omega

def record (net : Slice I32) (e : E) : Result (Slice I32) := do
  let q ← quarter_share (w.holes e)
  let (_, out) ← record_turn net (low w e) (high w e) (w.count e) q
  ok out

/-- For any prefix, every intermediate access and signed operation succeeds. -/
theorem accumulate [DecidableEq E] (order : List E) (distinct : order.Nodup)
    (zero : Stores net (fun _ => 0))
    (room : ∀ e, (low w e).val < net.length ∧ (high w e).val < net.length) :
    ∃ out, order.foldlM (record w) net = ok out ∧ out.length = net.length ∧
      Stores out (balance w order.toFinset) := by
  induction order using List.reverseRecOn with
  | nil =>
    exact ⟨net, rfl, rfl, by simpa [Stores, balance] using zero⟩
  | append_singleton l e ih =>
    obtain ⟨nd, _, fresh⟩ := List.nodup_append.mp distinct
    have outside : e ∉ l.toFinset := by
      simpa using fun h => fresh e h e (by simp) rfl
    obtain ⟨mid, init, len, content⟩ := ih nd
    obtain ⟨ha, hb⟩ := room e
    rw [← len] at ha hb
    obtain ⟨q, term, out, shares, run, value, size, store⟩ :=
      record_exact content (bounded w l.toFinset) _ _ ha hb (w.count e) _ (w.transverse e)
    refine ⟨out, ?_, size.trans len, ?_⟩
    · simp [List.foldlM_append, init, record, shares, run]
    · intro k hk
      rw [store k]
      have set : (l ++ [e]).toFinset = insert e l.toFinset := by ext; simp
      simp only [set, balance, Finset.sum_insert outside, value, flow]
      exact add_comm _ _

variable [Fintype E]

noncomputable def turns (e : E) : ℝ := (flow w e : ℝ) / 4

/-- A discrete voltage drop is measured from the lower to the upper vertex. -/
noncomputable def pickup (φ : Usize → ℝ) : ℝ :=
  ∑ e, turns w e * (φ (high w e) - φ (low w e))

/-- Summation by parts on all endpoints, including conducting walls. -/
theorem pairing (vertices : Finset Usize)
    (cover : ∀ e, low w e ∈ vertices ∧ high w e ∈ vertices) (φ : Usize → ℝ) :
    ∑ k ∈ vertices, (balance w Finset.univ k : ℝ) * φ k = -4 * pickup w φ := by
  simp only [balance, Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold pickup
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp [turns, (cover e).1, (cover e).2]
  ring

/-- A failed check has a witness potential supported at just that vertex. -/
theorem closed_iff (vertices : Finset Usize)
    (cover : ∀ e, low w e ∈ vertices ∧ high w e ∈ vertices)
    (room : ∀ k ∈ vertices, k.val < net.length)
    (store : Stores net (balance w Finset.univ)) :
    (∀ k ∈ vertices, imbalance net k = ok none) ↔ ∀ φ, pickup w φ = 0 := by
  constructor
  · intro h φ
    have p := pairing w vertices cover φ
    have zero (k) (hk : k ∈ vertices) := (checked store k (room k hk)).mp (h k hk)
    rw [Finset.sum_eq_zero fun k hk => by rw [zero k hk, Int.cast_zero, zero_mul]] at p
    exact (mul_eq_zero.mp p.symm).resolve_left (by norm_num)
  · intro h k hk
    apply (checked store k (room k hk)).mpr
    have p := pairing w vertices cover (fun i => if i = k then 1 else 0)
    rw [h, mul_zero] at p
    simpa [mul_ite, hk] using p

/-- Executing the extracted writes in any complete order is safe. The
extracted check accepts all vertices iff every discrete gradient gives zero pickup. -/
theorem gauge [DecidableEq E] (order : List E) (distinct : order.Nodup)
    (all : ∀ e, e ∈ order) (zero : Stores net (fun _ => 0)) (vertices : Finset Usize)
    (cover : ∀ e, low w e ∈ vertices ∧ high w e ∈ vertices)
    (room : ∀ k ∈ vertices, k.val < net.length) :
    ∃ out, order.foldlM (record w) net = ok out ∧
      ((∀ k ∈ vertices, imbalance out k = ok none) ↔ ∀ φ, pickup w φ = 0) := by
  obtain ⟨out, run, len, valid⟩ := accumulate w order distinct zero fun e =>
    ⟨room _ (cover e).1, room _ (cover e).2⟩
  have full : order.toFinset = Finset.univ := by ext e; simp [all]
  rw [full] at valid
  exact ⟨out, run, closed_iff w vertices cover (by rwa [len]) valid⟩

/-- Adding a potential difference to each midpoint edge voltage leaves the
field solver's terminal reading unchanged. -/
theorem voltage (closed : ∀ φ, pickup w φ = 0) (φ : Usize → ℝ)
    (t : E → Port.Tap) (length area : E → ℝ) (volume i : ℝ)
    (positive : ∀ e, 0 < area e) (cell : ∀ e, volume = area e * length e)
    (density : ∀ e, (t e).weight = turns w e / area e) :
    ∑ e, turns w e * (length e * ((t e).free.old + ((t e).driven i).new) / 2 +
      (φ (high w e) - φ (low w e))) = Port.voltage t volume i := by
  rw [← add_zero (Port.voltage t volume i), ← closed φ,
    Port.geometric t length area (turns w) volume i positive cell density, pickup,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

end Max.Field.Winding

/-- info: 'Max.Field.Winding.record_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Winding.record_exact

/-- info: 'Max.Field.Winding.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Winding.endpoint

/-- info: 'Max.Field.Winding.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Winding.bounded

/-- info: 'Max.Field.Winding.gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Winding.gauge

/-- info: 'Max.Field.Winding.voltage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.Field.Winding.voltage
