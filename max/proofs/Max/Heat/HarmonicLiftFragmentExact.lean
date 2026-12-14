import Max.Heat.HarmonicLiftShell
import Max.Heat.HarmonicLiftForced

/-!
# Exact cost of the heavy shell and island

In the one-question gap, consecutive heavy siblings either rule out
saving or allow a whole-sibling exchange. At the critical height,
localizing to the heavy ancestor reduces the overhead by one. Both
remaining two-block decisions then use the same forced rejections.
-/

namespace Max.HarmonicLiftFragment

open AdaptiveProbes FragmentPlan HarmonicLiftBatches HarmonicLiftAdaptive
open HarmonicLiftLocalization TreeLies

set_option autoImplicit false

variable {Q : Type*} {ask : Q → Word → Prop} {m r s a e k : ℕ}

/-- The largest heavy sibling alone forces the lower mixed budget. -/
theorem lower (model : Represented ask m) (valid : s < a) (shell : a < r)
    (within : r ≤ m) (prev : capacity (e-1) < m) (win : Wins ask k 0 (weight m r s a)) :
    max (m+1) (r-1+e) ≤ k := by
  have live (x) (hx : x ∈ extensions [] m) := (full m r s a x).mpr (by
    rwa [extensions_nil] at hx)
  obtain ⟨cost, bound⟩ := HarmonicLiftMixed.necessary model (by simp : [].length + m = m)
    (child within (by omega) true) List.nil_prefix (by omega) live
    (top_fresh valid shell within) win
  by_contra! low
  have le : k-(r-1) ≤ e-1 := by omega
  have := bound.trans (Nat.mul_le_mul le (Nat.sub_le_sub_right le 1))
  rw [← twice_capacity] at this
  omega

private theorem positive (big : 2 ≤ m) (room : m ≤ capacity e) : 0 < capacity (e-1) := by
  have ge : 3 ≤ e := by
    by_contra! small
    have le := Nat.mul_le_mul (by omega : e ≤ 2) (by omega : e-1 ≤ 1)
    rw [← twice_capacity] at le
    omega
  have le := Nat.mul_le_mul (by omega : 2 ≤ e-1) (by omega : 1 ≤ e-1-1)
  rw [← twice_capacity (e-1)] at le
  omega

private theorem localized (model : Represented ask m) (sel : Selects ask m)
    (valid : s < a) (shell : a < r) (within : r ≤ m)
    (prev : capacity (e-1) < m) (low : r ≤ capacity (e-1))
    (tight : r+e = m+2) (win : Wins ask (m+1) 0 (weight m r s a)) :
    s+2 ≤ capacity (e-2) ∧ m+4 ≤ capacity (e-1)+e := by
  have proper : 0 < (spine m r).length := by simp [spine]; omega
  have play := (critical model sel (cap m r s a) (full m r s a) proper (lca valid shell within)).mp win
  have step : capacity (e-1) = capacity (e-1-1)+(e-1-1) := by
    conv => lhs; rw [show e-1 = e-1-1+1 by omega, capacity]
  have path : spine m r <+: spine m s := by
    refine ⟨List.replicate (r-s) false, ?_⟩
    rw [spine, spine, ← List.replicate_add, show m-r+(r-s) = m-s by omega]
  have keep (x) (hx : 1 < weight m r s a x) :
      1 < restrict (spine m r) (weight m r s a) x := by
    rwa [restrict, if_pos ((lca valid shell within).common x hx)]
  have live (x) (hx : x ∈ block m r) : 0 < restrict (spine m r) (weight m r s a) x := by
    obtain ⟨v,hv,rfl⟩ := hx
    rw [restrict, if_pos (List.prefix_append ..), full, List.length_append, hv, size within]
  have needed := HarmonicLiftForced.necessary model (size within)
    (child within (by omega) true) (size (by omega : s ≤ m)) rfl
    (positive (by omega : 2 ≤ r) low) (by omega) (List.prefix_append ..) path
    (apart valid shell within) live (fun x hx => keep x (top_fresh valid shell within x hx))
    (fun x hx => keep x (island_fresh valid shell within x hx))
    (by rwa [show r-1+(e-1) = m by omega])
  rw [Nat.sub_sub] at needed step
  exact ⟨needed.1, by omega⟩

private theorem high (model : Represented ask m)
    (valid : s < a) (shell : a < r) (within : r ≤ m) (room : m ≤ capacity e)
    (large : capacity (e-1) < r) (win : Wins ask (r-1+e) 0 (weight m r s a)) :
    a+1 = r ∧ s+2 ≤ capacity (e-1) ∧ m+3 ≤ capacity (e-1)+e := by
  constructor
  · by_contra ne
    obtain _ | _ | h := r
    · omega
    · omega
    have st := shell_state valid (by omega : a < h+1) within
    obtain ⟨v,len,dis,fresh⟩ := st.small
    have bound := (HarmonicLiftConsecutive.necessary model (child within (by omega) true)
      len dis st.large fresh win).2
    rw [show h+2-1+e-(h+2) = e-1 by omega] at bound
    omega
  refine HarmonicLiftForced.necessary model (by simp : [].length + m = m)
    (child within (by omega) true) (size (by omega : s ≤ m)) rfl (positive (by omega) room)
    (by omega) List.nil_prefix List.nil_prefix (apart valid shell within) ?_
    (top_fresh valid shell within) (island_fresh valid shell within) win
  rw [extensions_nil]
  exact fun x => (full m r s a x).mpr

private theorem saving (model : Represented ask m) (sel : Selects ask m)
    (valid : s < a) (shell : a < r) (within : r ≤ m)
    (prev : capacity (e-1) < m) (room : m ≤ capacity e)
    (gap : m+2 ≤ r+e) (win : Wins ask (r-1+e) 0 (weight m r s a)) :
    saves m r s a e := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [saves]
    split
    case isFalse =>
      have := high model valid shell within room (by omega) win
      omega
    rename_i low
    by_cases easy : m+2 ≤ a+e
    · exact .inl (by omega)
    by_cases last : a = r
    · have tight : r+1+e = m+2 := by omega
      rw [show r+1-1+e = m+1 by omega] at win
      have := localized model sel valid shell within prev low tight win
      omega
    obtain _ | h := r
    · omega
    have st := shell_state valid (by omega : a < h+1) within
    obtain ⟨q,test⟩ := sel (spine m (h+2) ++ [true]) (by
      have := child (show h+2 ≤ m from within) (by omega) true
      omega)
    rw [show h+2-1+e = h+e+1 by omega] at win
    have no := (HarmonicLiftPeel.peel model sel st prev low gap test).mp win
    rw [reject valid shell within test, Nat.add_sub_cancel] at no
    have bound := lower model valid (by omega : a < h+1) (by omega) prev no
    have next := ih (by omega) (by omega) (by omega) no
    simpa only [saves, if_pos (by omega : h+1 ≤ capacity (e-1))] using next

/-- Unrestricted strategies, all strict tuples and every remaining budget. -/
theorem exact_budget (model : Represented ask m) (sel : Selects ask m)
    (valid : s < a) (shell : a < r) (within : r ≤ m)
    (prev : capacity (e-1) < m) (room : m ≤ capacity e) :
    Wins ask k 0 (weight m r s a) ↔ budget m r s a e ≤ k := by
  constructor
  · intro win
    have bound := lower model valid shell within prev win
    unfold budget
    split
    · exact bound
    rename_i lose
    by_contra! cheap
    exact lose (saving model sel valid shell within prev room (by omega) (win.pad (by omega)))
  intro le
  obtain ⟨_,plan⟩ := exists_plan (s := s) shell prev room
  exact (sufficient sel valid shell within prev room plan (cap m r s a)
    (fun x => (full m r s a x).mp) (fun x => (heavy valid shell within x).mp)).pad le

/-- Visible erasures cost one probe each. Every strict tuple is nonterminal. -/
theorem with_erasures (model : Represented ask m) (sel : Selects ask m)
    (valid : s < a) (shell : a < r) (within : r ≤ m)
    (prev : capacity (e-1) < m) (room : m ≤ capacity e) (u : ℕ) :
    Wins ask k u (weight m r s a) ↔ budget m r s a e + u ≤ k := by
  have exact₀ := exact_budget (k := k-u) model sel valid shell within prev room
  constructor
  · intro win
    have hard : ¬ Done (weight m r s a) := by
      intro stop
      have := lower (k := 0) model valid shell within prev stop
      omega
    obtain ⟨_, clean⟩ := win.strip hard
    have := exact₀.mp clean
    omega
  intro le
  simpa only [Nat.sub_add_cancel (by omega : u ≤ k)] using
    (exact₀.mpr (by omega)).retry u

end Max.HarmonicLiftFragment
