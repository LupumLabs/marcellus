import Mhd.Bridges.RankOneKypMomentSeparator
import Mhd.Bridges.RankOneKypMomentJoin

/-! A 91-matrix replay for all 308 original bidegree indices. -/

namespace Mhd.RankOneKypMomentCover.Separator

open Aeneas Aeneas.Std
open Mhd.Generated.RankOneKypMomentCover.moment_cover.kernel
open Mhd.Certificates.PositiveDefinite

-- Keep each original strip inside one cubic piece. In particular, the last
-- piece for speed index zero also contains the entire upper slow strip.
private def fastSpans (i : Fin 7) : List Span :=
  match i.val with
  | 0 => [⟨38400#u32,64000#u32⟩, ⟨64000#u32,70400#u32⟩, ⟨70400#u32,89600#u32⟩]
  | 2 | 3 => []
  | 6 => [⟨38400#u32,57600#u32⟩, ⟨57600#u32,64000#u32⟩,
          ⟨64000#u32,76800#u32⟩, ⟨76800#u32,89600#u32⟩]
  | _ => [⟨38400#u32,64000#u32⟩, ⟨64000#u32,89600#u32⟩]

private def pieces (i : Fin 7) : List Cell :=
  let fast := (fastSpans i).map fun t => Cell.mk (boxes 0).rho t
  -- Extend the two slow pieces at index 5 up to the neighboring fast ticks.
  -- They certify the shared face outside [64000,70400] via the speed identity.
  let low := match i.val with
    | 0 => [boxes 8, boxes 9]
    | 1 | 6 => []
    | 5 => [⟨(boxes 8).rho, ⟨38400#u32,64000#u32⟩⟩]
    | _ => [⟨(boxes 8).rho, ⟨38400#u32,57600#u32⟩⟩]
  let high := match i.val with
    | 5 => [⟨(boxes 10).rho, ⟨70400#u32,89600#u32⟩⟩]
    | 6 => []
    | _ => [boxes 10]
  fast ++ low ++ high

-- Each elevated piece supplies both cubic halves at the specified midpoint.
private def raised (i : Fin 7) : List (Cell × U32) :=
  match i.val with
  | 1 => [(⟨(boxes 8).rho, ⟨38400#u32,57600#u32⟩⟩, 48000#u32)]
  | 2 | 3 => [(⟨(boxes 0).rho, ⟨38400#u32,89600#u32⟩⟩, 64000#u32)]
  | _ => []

private def adjacent (c d : Cell) : Bool :=
  decide (c.rho.lo = d.rho.lo ∧ c.rho.hi = d.rho.hi ∧ c.t.hi = d.t.lo ∧
    c.t.lo.val < c.t.hi.val ∧ d.t.lo.val < d.t.hi.val)

private def selected (cs : List Cell) (c : Cell) : List (Fin 4) :=
  [1,2] ++ (if cs.any (adjacent · c) then [] else [0]) ++
    (if cs.any (adjacent c) then [] else [3])

private def covers (i k : Fin 7) (d c : Cell) : Bool :=
  decide (((i = k ∧ d.rho.lo = c.rho.lo ∧ d.rho.hi = c.rho.hi) ∨
    (i = 6 ∧ k = 0 ∧ d.rho.hi = c.rho.lo)) ∧ c.t.lo.val < c.t.hi.val ∧
    c.t.lo.val ≤ d.t.lo.val ∧ d.t.lo.val ≤ d.t.hi.val ∧ d.t.hi.val ≤ c.t.hi.val)

-- At speed 503/500, recover the shared endpoint from indices 5 and 1
-- wherever both neighboring rows cover the requested transverse span.
private def mixed (k : Fin 7) (c : Cell) : Bool :=
  decide (k = 0 ∧ c.rho.lo = (boxes 0).rho.lo ∧ c.rho.hi = (boxes 0).rho.hi) &&
    (pieces 5).any (covers 5 5 ⟨(boxes 8).rho,c.t⟩) &&
    (pieces 1).any (covers 1 1 ⟨(boxes 0).rho,c.t⟩)

private def tests (i : Fin 7) : List (Fin 8 → Fin 8 → ℤ) :=
  ((pieces i).flatMap fun c =>
    if mixed i c then [] else (selected (pieces i) c).map (Affine.coeff c first last i)) ++
    ((raised i).flatMap fun p => (List.finRange 5).map (Affine.elevated p.1 first last i))

example : (∑ i : Fin 7, (tests i).length) = 91 := by decide +kernel

private def halves (i k : Fin 7) (d : Cell) (p : Cell × U32) : Bool :=
  let (c,m) := p
  decide (2*m.val = c.t.lo.val + c.t.hi.val) &&
    (covers i k d ⟨c.rho,⟨c.t.lo,m⟩⟩ || covers i k d ⟨c.rho,⟨m,c.t.hi⟩⟩)

private def source (n : Fin 11) (i : Fin 7) : Fin 7 :=
  if i = 6 ∧ 8 ≤ n.val then 0 else i

private theorem coverage : ∀ n i, let k := source n i
    ((pieces k).any (covers i k (boxes n)) || (raised k).any (halves i k (boxes n))) = true := by
  decide +kernel

-- The speed widths 18048 and 1152 reduce to 47 and 3. Each interior
-- coefficient must carry the width of the opposite interval.
private theorem speed_identity :
    Bernstein.speedIdentity (boxes 8).rho (boxes 0).rho 47 3 = true := by decide +kernel

example : Bernstein.speedIdentity (boxes 8).rho (boxes 0).rho 3 47 = false := by decide +kernel

-- The gap between the two extended slow pieces still needs both interior tests.
example : mixed 0 (boxes 4) = false := by decide +kernel

-- A gap cannot discharge either endpoint check.
example : adjacent (boxes 0) (boxes 2) = false := by decide +kernel

-- Removing the first fast piece leaves the lower edge uncovered.
example : (pieces 6).tail.any (covers 6 6 (boxes 0)) = false := by decide +kernel

-- Integer division on an odd width cannot justify the half-interval rule.
example : halves 2 2 (boxes 0)
    (⟨(boxes 0).rho, ⟨38400#u32,51201#u32⟩⟩, 44800#u32) = false := by decide +kernel

-- Moving the midpoint one tick still contains the first strip in the left
-- child, but does not justify the elevated-to-cubic conversion.
example : halves 2 2 (boxes 0)
    (⟨(boxes 0).rho, ⟨38400#u32,89600#u32⟩⟩, 64001#u32) = false := by decide +kernel

-- The two-piece field certificate at 203/600 straddles an original strip.
example : ([⟨(boxes 0).rho, ⟨38400#u32,64960#u32⟩⟩,
    ⟨(boxes 0).rho, ⟨64960#u32,89600#u32⟩⟩] : List Cell).any
    (covers 0 0 (boxes 4)) = false := by decide +kernel

-- Elevated checks do not imply the cubic checks on their unsplit parent.
example : check (Affine.coeff ⟨(boxes 0).rho, ⟨38400#u32,89600#u32⟩⟩ first last 2 1)
    = false := by decide +kernel

-- At tick 64000 both controls contribute equally, even at the start of a strip.
example : Affine.coeff (boxes 4) first last 0 0 0 0 ≠
    4 * 192000 * Bernstein.coeff (boxes 4) first 0 0 0 0 := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem checked (i : Fin 7) : (tests i).all check = true := by
  fin_cases i <;> decide +kernel

private def SelectedPass (k : Fin 7) : Prop :=
  ∀ c ∈ pieces k, ∀ j ∈ selected (pieces k) c, check (Affine.coeff c first last k j) = true

private theorem direct {k : Fin 7} {c : Cell} (hm : mixed k c = false)
    (hc : c ∈ pieces k) {j : Fin 4}
    (hj : j ∈ selected (pieces k) c) : check (Affine.coeff c first last k j) = true := by
  apply List.all_eq_true.mp (checked k)
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
  simp only [hm, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_map_of_mem hj

private theorem ordinary {k : Fin 7} (hk : k ≠ 0) : SelectedPass k :=
  fun _ hc _ hj => direct (by simp [mixed, hk]) hc hj

private theorem endpoints {k : Fin 7} (ok : SelectedPass k) {c d : Cell}
    (hc : c ∈ pieces k) (hd : d ∈ pieces k)
    (ha : adjacent c d = true) :
    check (Affine.coeff c first last k 3) = true ∧
    check (Affine.coeff d first last k 0) = true := by
  have h₂ := ok c hc 2 (by simp [selected])
  have h₁ := ok d hd 1 (by simp [selected])
  rcases c with ⟨⟨l,r⟩, a,m⟩
  rcases d with ⟨⟨l',r'⟩, m',b⟩
  simp only [adjacent, decide_eq_true_eq] at ha
  obtain ⟨rfl,rfl,rfl,hl,hr⟩ := ha
  exact Affine.join hl hr h₂ h₁

private theorem piece {k : Fin 7} (ok : SelectedPass k) {c : Cell} (hc : c ∈ pieces k) :
    ∀ j, check (Affine.coeff c first last k j) = true := by
  intro j
  fin_cases j
  · by_cases h : (pieces k).any (adjacent · c) = true
    · obtain ⟨d, hd, ha⟩ := List.any_eq_true.mp h
      exact (endpoints ok hd hc ha).2
    · exact ok c hc 0 (by simp [selected, h])
  · exact ok c hc 1 (by simp [selected])
  · exact ok c hc 2 (by simp [selected])
  · by_cases h : (pieces k).any (adjacent c) = true
    · obtain ⟨d, hd, ha⟩ := List.any_eq_true.mp h
      exact (endpoints ok hc hd ha).1
    · exact ok c hc 3 (by simp [selected, h])

private theorem recover {i k : Fin 7} {d c : Cell} (h : covers i k d c = true)
    (hc : ∀ j, check (Affine.coeff c first last k j) = true) :
    ∀ j, check (Affine.coeff d first last i j) = true := by
  simp only [covers, decide_eq_true_eq] at h
  obtain ⟨hs,hw,hl,ht,hr⟩ := h
  have hp := Affine.restrict (ρ := c.rho) (s := c.t) (t := d.t) hw hl ht hr hc
  rcases hs with ⟨rfl,h₁,h₂⟩ | ⟨rfl,rfl,he⟩
  · have eq : d.rho = c.rho := by
      rw [show d.rho = ⟨d.rho.lo,d.rho.hi⟩ from rfl, h₁, h₂]
    rw [← eq] at hp
    exact hp
  · rw [← Affine.speed_join d.rho c.rho d.t first last he] at hp
    exact hp

private theorem selected_pass (k : Fin 7) : SelectedPass k := by
  intro c hc j hj
  cases hm : mixed k c with
  | false => exact direct hm hc hj
  | true =>
    simp only [mixed, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hm
    obtain ⟨⟨⟨rfl,h₁,h₂⟩, l,hl,cl⟩, r,hr,cr⟩ := hm
    have left := recover cl (piece (ordinary (by decide)) hl)
    have right := recover cr (piece (ordinary (by decide)) hr)
    have eq : c = ⟨(boxes 0).rho,c.t⟩ := by
      rw [show c = ⟨⟨c.rho.lo,c.rho.hi⟩,c.t⟩ from rfl, h₁, h₂]
    rw [eq]
    exact Affine.speed_mix speed_identity (by decide) (by decide) left right j

theorem positive (n : Fin 11) :
    ∀ i j, check (Affine.coeff (boxes n) first last i j) = true := by
  intro i
  let k := source n i
  have h := coverage n i
  simp only [Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
    exact recover h (piece (selected_pass k) hc)
  obtain ⟨⟨c,m⟩, hc, h⟩ := List.any_eq_true.mp h
  simp only [halves, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  have elevated (j : Fin 5) : check (Affine.elevated c first last k j) = true := by
    apply List.all_eq_true.mp (checked k)
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(c,m), hc, List.mem_map_of_mem (List.mem_finRange j)⟩)
  have both := Affine.elevated_midpoint (ρ := c.rho) (t := c.t) m h.1 elevated
  exact h.2.elim (fun hl => recover hl both.1) (fun hr => recover hr both.2)

end Mhd.RankOneKypMomentCover.Separator
