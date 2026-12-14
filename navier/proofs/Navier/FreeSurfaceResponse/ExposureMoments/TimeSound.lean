import Navier.FreeSurfaceResponse.ExposureMoments.TimeGram

/-! Soundness of `time_tables`. The masses are `w_c / Σ w` by restoring division, the node
amplitudes `k0 (d · n_i) h_α` are enclosed at Q50 for every node of the cell's method (zero above
it), and `accumulate` adds `m_c Σ_α g_α a_α` and `m_c Σ_αβ a_α G_αβ a_β` outward. So the tables
enclose, at Q62, the duration-weighted sums over all cells, empty end cells and unequal clipped
durations included. -/

namespace Navier.FreeSurfaceResponse.ExposureMoments

set_option autoImplicit false

noncomputable section

/-! ### `ratio` -/

theorem ratio_loop {total : ℤ} (ht : 0 < total) (w : ℤ) :
    ∀ n (state : ℤ × ℤ), 0 ≤ state.1 → 0 ≤ state.2 → state.2 < total →
      let final := (List.range n).foldl (ratio_step total) state
      final.1 * total + final.2 = (state.1 * total + state.2) * 2 ^ n ∧ 0 ≤ final.1 ∧ 0 ≤ final.2 ∧
        final.2 < total
  | 0, state, h1, h2, h3 => by simp [h1, h2, h3]
  | n + 1, state, h1, h2, h3 => by
    simp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨e, q0, r0, r1⟩ := ratio_loop ht w n state h1 h2 h3
    set s := (List.range n).foldl (ratio_step total) state
    unfold ratio_step
    split_ifs with hc
    · refine ⟨?_, by omega, by omega, by omega⟩
      simp only
      rw [pow_succ]
      linarith
    · refine ⟨?_, by omega, by omega, by omega⟩
      simp only
      rw [pow_succ]
      linarith

/-- `ratio w total bits` encloses `w / total` at `2^-bits`, inside `[0, 2^bits]`. -/
theorem ratio_words {w total : ℤ} (h0 : 0 ≤ w) (h1 : w ≤ total) (ht : 0 < total) (bits : ℕ) :
    InWords bits (ratio w total bits) ((w : ℝ) / total) ∧ 0 ≤ (ratio w total bits).1 ∧
      (ratio w total bits).2 ≤ 2 ^ bits := by
  unfold ratio
  dsimp only
  rw [Int.tdiv_eq_ediv_of_nonneg h0]
  have r0 := Int.emod_nonneg w ht.ne'
  have r1 := Int.emod_lt_of_pos w ht
  have q0 : 0 ≤ w / total := Int.ediv_nonneg h0 ht.le
  have rdef : w - w / total * total = w % total := by rw [Int.emod_def]; ring
  obtain ⟨e, f0, g0, g1⟩ := ratio_loop ht w bits (w / total, w - w / total * total) q0
    (by simp only; rw [rdef]; exact r0) (by simp only; rw [rdef]; exact r1)
  simp only at e f0 g0 g1
  set final := (List.range bits).foldl (ratio_step total) (w / total, w - w / total * total)
  have e' : final.1 * total + final.2 = w * 2 ^ bits := by rw [e]; ring
  have htR : (0 : ℝ) < total := by exact_mod_cast ht
  have hP : (0 : ℝ) < 2 ^ bits := by positivity
  have eR : (final.1 : ℝ) * total + final.2 = w * 2 ^ bits := by exact_mod_cast e'
  have g0R : (0 : ℝ) ≤ final.2 := by exact_mod_cast g0
  have g1R : (final.2 : ℝ) < total := by exact_mod_cast g1
  have hw2 : w * 2 ^ bits ≤ total * 2 ^ bits := mul_le_mul_of_nonneg_right h1 (by positivity)
  have upper : final.1 ≤ 2 ^ bits := by
    have : final.1 * total ≤ 2 ^ bits * total := by linarith
    exact Int.le_of_mul_le_mul_right this ht
  refine ⟨⟨?_, ?_⟩, f0, ?_⟩
  · rw [div_le_iff₀ hP, div_mul_eq_mul_div, le_div_iff₀ htR]
    linarith
  · simp only
    split_ifs with hr
    · rw [hr, Int.cast_zero, add_zero] at eR
      rw [div_le_div_iff₀ htR hP]
      linarith
    · rw [div_le_div_iff₀ htR hP]
      push_cast
      linarith
  · split_ifs with hr
    · exact upper
    · have : final.1 * total < 2 ^ bits * total := by
        have : 0 < final.2 := lt_of_le_of_ne g0 (Ne.symm hr)
        linarith
      have : final.1 < 2 ^ bits := lt_of_mul_lt_mul_right this ht.le
      omega

/-! ### `amplitudes` -/

theorem amplitude_fold_error (cell : CellWords) (factors : Factors) (index : ℕ)
    (L : List (ℕ × Fin 6)) (r : ExposureMomentRefusal) :
    L.foldl (amplitude_step cell factors index) (.error r) = .error r := by
  induction L with
  | nil => rfl
  | cons s rest ih => simp only [List.foldl_cons, amplitude_step, ih]

/-- What a successful amplitude fold wrote: the decoded amplitude at every listed site, the
initial word elsewhere. -/
theorem amplitude_fold (cell : CellWords) (factors : Factors) (index : ℕ) (L : List (ℕ × Fin 6))
    (init out : Fin 3 → Fin 6 → Interval)
    (h : L.foldl (amplitude_step cell factors index) (.ok init) = .ok out) :
    ∀ node b, ((node.val, b) ∈ L → ∃ height w,
        decode (node_heights cell node.val (modeOf b) (phaseOf b)) = some height ∧
        amplitude factors (modeOf b) height = some w ∧ out node b = w) ∧
      ((node.val, b) ∉ L → out node b = init node b) := by
  induction L generalizing init with
  | nil =>
    simp only [List.foldl_nil, Except.ok.injEq] at h
    subst h
    intro node b
    simp
  | cons s rest ih =>
    simp only [List.foldl_cons] at h
    cases hd : decode (node_heights cell s.1 (modeOf s.2) (phaseOf s.2)) with
    | none =>
      simp only [amplitude_step, hd] at h
      rw [amplitude_fold_error] at h
      exact absurd h (by simp)
    | some height =>
      cases ha : amplitude factors (modeOf s.2) height with
      | none =>
        simp only [amplitude_step, hd, ha] at h
        rw [amplitude_fold_error] at h
        exact absurd h (by simp)
      | some w =>
        simp only [amplitude_step, hd, ha] at h
        have step := ih _ h
        intro node b
        obtain ⟨i1, i2⟩ := step node b
        refine ⟨fun hmem => ?_, fun hmem => ?_⟩
        · by_cases hr : (node.val, b) ∈ rest
          · exact i1 hr
          · have hs : (node.val, b) = s := by
              rcases List.mem_cons.mp hmem with h | h
              · exact h
              · exact absurd h hr
            rw [i2 hr]
            obtain ⟨e1, e2⟩ := Prod.ext_iff.mp hs
            simp only at e1 e2
            refine ⟨height, w, ?_, ?_, ?_⟩
            · rw [← e1, ← e2] at hd; exact hd
            · rw [← e2] at ha; exact ha
            · simp [e1, e2]
        · have hr : (node.val, b) ∉ rest := fun h => hmem (List.mem_cons_of_mem s h)
          have hs : ¬(node.val = s.1 ∧ b = s.2) := fun h => hmem (by
            rw [show (node.val, b) = s from Prod.ext h.1 h.2]; exact List.mem_cons_self)
          rw [i2 hr]
          simp [hs]

theorem mem_amplitude_sites (stages node : ℕ) (b : Fin 6) :
    (node, b) ∈ amplitude_sites stages ↔ node ≤ stages := by
  simp [amplitude_sites]

/-- Node values of a cell: `k0 (d · n_i) h_α` for the method's nodes, zero above them. -/
def nodeTrue (factors : Factors) (cell : CellWords) (alpha : Fin 3) (b : Fin 6) : ℝ :=
  if alpha.val ≤ cell.stages then
    kValue factors (modeOf b) * wordValue (node_heights cell alpha.val (modeOf b) (phaseOf b))
  else 0

/-- Successful amplitudes enclose the node values at Q50 and stay inside `(-2^62, 2^62)`. -/
theorem amplitudes_words {cell : CellWords} {factors : Factors} (hs : Significands factors)
    {index : ℕ} {out : Fin 3 → Fin 6 → Interval} (h : amplitudes cell factors index = .ok out) :
    ∀ alpha b, InWords 50 (out alpha b) (nodeTrue factors cell alpha b) ∧
      -AMPLITUDE_LIMIT < (out alpha b).1 ∧ (out alpha b).2 < AMPLITUDE_LIMIT := by
  intro alpha b
  have fold := amplitude_fold cell factors index _ _ out h alpha b
  by_cases hn : alpha.val ≤ cell.stages
  · obtain ⟨height, w, hd, ha, ho⟩ := fold.1 ((mem_amplitude_sites _ _ _).mpr hn)
    rw [ho]
    refine ⟨?_, amplitude_range ha⟩
    simp only [nodeTrue, if_pos hn, wordValue_of_decode hd]
    exact amplitude_words hs (modeOf b) (decode_mantissa_lt hd) ha
  · rw [fold.2 (fun hm => hn ((mem_amplitude_sites _ _ _).mp hm))]
    simp only [nodeTrue, if_neg hn]
    refine ⟨zero_words 50, ?_, ?_⟩ <;> unfold AMPLITUDE_LIMIT <;> norm_num

/-! ### `accumulate` -/

theorem foldl3_words {q : ℕ} (f : Fin 3 → Interval) (g : Fin 3 → ℝ) (h : ∀ i, InWords q (f i) (g i)) :
    InWords q ((List.finRange 3).foldl (fun acc i => sum acc (f i)) (0, 0)) (∑ i, g i) := by
  have := foldl_sum_words (List.finRange 3) f g (fun i _ => h i) (zero_words q)
  rwa [zero_add, finRange_sum] at this

/-- One cell of `accumulate`: the cell means and pair means, scaled by the mass, are added. -/
theorem accumulate_words {tables : TimeTables} {mass : Interval} {gram : Gram}
    {amp : Fin 3 → Fin 6 → Interval} {m : ℝ} {g : Fin 3 → ℝ} {G : Fin 3 → Fin 3 → ℝ}
    {a : Fin 3 → Fin 6 → ℝ} {M : Fin 6 → ℝ} {P : Fin 6 → Fin 6 → ℝ}
    (hmass : InWords 53 mass m) (hg : ∀ alpha, InWords 62 (gram.mean alpha) (g alpha))
    (hG : ∀ alpha beta, InWords 62 (gram.pair alpha beta) (G alpha beta))
    (ha : ∀ alpha b, InWords 50 (amp alpha b) (a alpha b))
    (hM : ∀ b, InWords 62 (tables.mean b) (M b))
    (hP : ∀ x y, x ≤ y → InWords 62 (tables.pair x y) (P x y)) :
    (∀ b, InWords 62 ((accumulate tables mass gram amp).mean b)
        (M b + m * ∑ alpha, g alpha * a alpha b)) ∧
      (∀ x y, x ≤ y → InWords 62 ((accumulate tables mass gram amp).pair x y)
        (P x y + m * ∑ alpha, a alpha x * ∑ beta, G alpha beta * a beta y)) ∧
      (∀ x y, ¬ x ≤ y → (accumulate tables mass gram amp).pair x y = tables.pair x y) := by
  have nodes : ∀ alpha b, InWords 49 (node_value gram amp alpha b)
      (∑ beta, G alpha beta * a beta b) := fun alpha b => by
    unfold node_value
    refine outward_words (q := 49) (s := TIME_BITS + AMPLITUDE_BITS - NODE_BITS) ?_
    rw [show 49 + (TIME_BITS + AMPLITUDE_BITS - NODE_BITS) = 62 + 50 by rfl]
    exact foldl3_words _ _ fun beta => product_raw_words (hG alpha beta) (ha beta b)
  have cells : ∀ b, InWords 46 (cell_mean gram amp b) (∑ alpha, g alpha * a alpha b) := fun b => by
    unfold cell_mean
    refine outward_words (q := 46) (s := TIME_BITS + AMPLITUDE_BITS - CELL_BITS) ?_
    rw [show 46 + (TIME_BITS + AMPLITUDE_BITS - CELL_BITS) = 62 + 50 by rfl]
    exact foldl3_words _ _ fun alpha => product_raw_words (hg alpha) (ha alpha b)
  have pairs : ∀ x y, InWords 46 (cell_pair gram amp x y)
      (∑ alpha, a alpha x * ∑ beta, G alpha beta * a beta y) := fun x y => by
    unfold cell_pair
    refine outward_words (q := 46) (s := AMPLITUDE_BITS + NODE_BITS - CELL_BITS) ?_
    rw [show 46 + (AMPLITUDE_BITS + NODE_BITS - CELL_BITS) = 50 + 49 by rfl]
    exact foldl3_words _ _ fun alpha => product_raw_words (ha alpha x) (nodes alpha y)
  refine ⟨fun b => ?_, fun x y hxy => ?_, fun x y hxy => ?_⟩
  · simp only [accumulate]
    exact sum_words (hM b) (product_words_words (p₁ := 53) (p₂ := 46) (by rfl) hmass (cells b))
  · simp only [accumulate, if_pos hxy]
    exact sum_words (hP x y hxy)
      (product_words_words (p₁ := 53) (p₂ := 46) (by rfl) hmass (pairs x y))
  · simp only [accumulate, if_neg hxy]

/-! ### The cell loop -/

/-- `(index, cell)` entries in loop order. -/
def entriesOf (cells : List CellWords) : List (ℕ × CellWords) :=
  cells.zipIdx.map fun entry => (entry.2, entry.1)

/-- `dur_c (θ₁ - θ₀)` on the duration grid. -/
def weightOf (shutter : ℤ × ℤ) (words : List ℤ) (count index : ℕ) : ℤ :=
  words.getD index 0 * ((clipped index count shutter).2 - (clipped index count shutter).1)

def totalWeight (shutter : ℤ × ℤ) (words : List ℤ) (count : ℕ) : ℤ :=
  ((List.range count).map (weightOf shutter words count)).foldl (· + ·) 0

def cellMeanTrue (factors : Factors) (cell : CellWords) (times : ℤ × ℤ) (b : Fin 6) : ℝ :=
  ∑ alpha, gTrue cell.stages times alpha * nodeTrue factors cell alpha b

def cellPairTrue (factors : Factors) (cell : CellWords) (times : ℤ × ℤ) (x y : Fin 6) : ℝ :=
  ∑ alpha, nodeTrue factors cell alpha x * ∑ beta, GTrue cell.stages times alpha beta *
    nodeTrue factors cell beta y

theorem cellPairTrue_symm (factors : Factors) (cell : CellWords) (times : ℤ × ℤ) (x y : Fin 6) :
    cellPairTrue factors cell times x y = cellPairTrue factors cell times y x := by
  unfold cellPairTrue
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun alpha _ => Finset.sum_congr rfl fun beta _ => ?_
  rw [GTrue_symm]
  ring

/-- The exact time mean table: `Σ_c (w_c / Σ w) Σ_α g_α a_α[b]`. -/
def timeMeanTrue (factors : Factors) (shutter : ℤ × ℤ) (words : List ℤ) (cells : List CellWords)
    (b : Fin 6) : ℝ :=
  ((entriesOf cells).map fun entry =>
    (weightOf shutter words cells.length entry.1 : ℝ) / totalWeight shutter words cells.length *
      cellMeanTrue factors entry.2 (clipped entry.1 cells.length shutter) b).sum

/-- The exact time pair table: `Σ_c (w_c / Σ w) Σ_αβ a_α[x] G_αβ a_β[y]`. -/
def timePairTrue (factors : Factors) (shutter : ℤ × ℤ) (words : List ℤ) (cells : List CellWords)
    (x y : Fin 6) : ℝ :=
  ((entriesOf cells).map fun entry =>
    (weightOf shutter words cells.length entry.1 : ℝ) / totalWeight shutter words cells.length *
      cellPairTrue factors entry.2 (clipped entry.1 cells.length shutter) x y).sum

theorem foldl_add (l : List ℤ) (a : ℤ) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x rest ih => simp only [List.foldl_cons, List.sum_cons, ih]; ring

theorem mem_entriesOf {cells : List CellWords} {entry : ℕ × CellWords} (h : entry ∈ entriesOf cells) :
    entry.1 < cells.length := by
  simp only [entriesOf, List.mem_map] at h
  obtain ⟨e, he, rfl⟩ := h
  have := (List.mem_zipIdx he).2.1
  simpa using this

/-- What the cell loop knows about every cell. -/
structure CellFacts (factors : Factors) (shutter : ℤ × ℤ) (words : List ℤ) (count : ℕ) (total : ℤ)
    (entry : ℕ × CellWords) : Prop where
  index : entry.1 < count
  clipped : Clipped (clipped entry.1 count shutter)
  weight : 0 ≤ weightOf shutter words count entry.1 ∧ weightOf shutter words count entry.1 ≤ total

/-- The cell loop over a list of entries encloses the partial sums. -/
theorem cell_loop {factors : Factors} (hs : Significands factors) {shutter : ℤ × ℤ} {words : List ℤ}
    {count : ℕ} {total : ℤ} (ht : 0 < total) :
    ∀ (L : List (ℕ × CellWords)) (T T' : TimeTables) (M : Fin 6 → ℝ) (P : Fin 6 → Fin 6 → ℝ),
      (∀ entry ∈ L, CellFacts factors shutter words count total entry) →
      (∀ b, InWords 62 (T.mean b) (M b)) → (∀ x y, x ≤ y → InWords 62 (T.pair x y) (P x y)) →
      (∀ x y, ¬ x ≤ y → T.pair x y = (0, 0)) →
      L.foldl (cell_step factors shutter ((List.range count).map (weightOf shutter words count)) total
        count) (.ok T) = .ok T' →
      (∀ b, InWords 62 (T'.mean b) (M b + (L.map fun entry =>
        (weightOf shutter words count entry.1 : ℝ) / total *
          cellMeanTrue factors entry.2 (clipped entry.1 count shutter) b).sum)) ∧
      (∀ x y, x ≤ y → InWords 62 (T'.pair x y) (P x y + (L.map fun entry =>
        (weightOf shutter words count entry.1 : ℝ) / total *
          cellPairTrue factors entry.2 (clipped entry.1 count shutter) x y).sum)) ∧
      (∀ x y, ¬ x ≤ y → T'.pair x y = (0, 0))
  | [], T, T', M, P, _, hM, hP, hZ, h => by
    simp only [List.foldl_nil, Except.ok.injEq] at h
    subst h
    exact ⟨fun b => by simpa using hM b, fun x y hxy => by simpa using hP x y hxy, hZ⟩
  | entry :: rest, T, T', M, P, hfacts, hM, hP, hZ, h => by
    simp only [List.foldl_cons] at h
    have stuck : ∀ (l : List (ℕ × CellWords)) (r : ExposureMomentRefusal),
        l.foldl (cell_step factors shutter ((List.range count).map (weightOf shutter words count))
          total count) (.error r) = .error r := by
      intro l r
      induction l with
      | nil => rfl
      | cons e l ih => simp only [List.foldl_cons, cell_step, ih]
    cases hamp : amplitudes entry.2 factors entry.1 with
    | error r =>
      simp only [cell_step, hamp] at h
      rw [stuck] at h
      exact absurd h (by simp)
    | ok amp =>
      simp only [cell_step, hamp] at h
      have facts := hfacts entry List.mem_cons_self
      have hw : ((List.range count).map (weightOf shutter words count)).getD entry.1 0 =
          weightOf shutter words count entry.1 := by
        rw [List.getD_eq_getElem _ _ (by simpa using facts.index), List.getElem_map,
          List.getElem_range]
      rw [hw] at h
      have mass := ratio_words facts.weight.1 facts.weight.2 ht MASS_BITS
      have means := power_mean_words facts.clipped
      have gw := gram_words entry.2.stages facts.clipped means
      have aw := amplitudes_words hs hamp
      obtain ⟨am, ap, az⟩ := accumulate_words mass.1 gw.1 gw.2 (fun alpha b => (aw alpha b).1) hM hP
      have ih := cell_loop hs ht rest _ T' _ _ (fun e he => hfacts e (List.mem_cons_of_mem _ he))
        am ap (fun x y hxy => by rw [az x y hxy]; exact hZ x y hxy) h
      obtain ⟨i1, i2, i3⟩ := ih
      refine ⟨fun b => ?_, fun x y hxy => ?_, i3⟩
      · have := i1 b
        simp only [List.map_cons, List.sum_cons]
        convert this using 1
        unfold cellMeanTrue
        ring
      · have := i2 x y hxy
        simp only [List.map_cons, List.sum_cons]
        convert this using 1
        unfold cellPairTrue
        ring

/-- What a successful `time_tables` run established: the decoded words, the facts of every cell,
the cell loop's result and the final mirror. -/
structure TimeRun (identity : Identity) (T : TimeTables) (f : Factors) (s : ℤ × ℤ) (words : List ℤ)
    (T0 : TimeTables) : Prop where
  factors : factors identity = .ok f
  shutter : shutter_words identity = .ok s
  durations : durations identity.lineage.cells = .ok words
  significands : Significands f
  count : identity.lineage.cells.length ≤ MAX_CELLS
  positive : 0 < totalWeight s words identity.lineage.cells.length
  total : totalWeight s words identity.lineage.cells.length =
    ((List.range identity.lineage.cells.length).map (weightOf s words identity.lineage.cells.length)).sum
  facts : ∀ entry ∈ entriesOf identity.lineage.cells, CellFacts f s words identity.lineage.cells.length
    (totalWeight s words identity.lineage.cells.length) entry
  loop : (entriesOf identity.lineage.cells).foldl (cell_step f s ((List.range
    identity.lineage.cells.length).map (weightOf s words identity.lineage.cells.length))
    (totalWeight s words identity.lineage.cells.length) identity.lineage.cells.length)
    (.ok ⟨fun _ => (0, 0), fun _ _ => (0, 0)⟩) = .ok T0
  mirror : T = ⟨T0.mean, fun x y => if x ≤ y then T0.pair x y else T0.pair y x⟩

theorem time_tables_run {identity : Identity} {T : TimeTables} (h : time_tables identity = .ok T) :
    ∃ f s words T0, TimeRun identity T f s words T0 := by
  unfold time_tables at h
  simp only at h
  split_ifs at h with hshape
  have hcount : identity.lineage.cells.length ≤ MAX_CELLS := by
    simp only [shaped, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hshape
    push Not at hshape
    exact hshape.1.2
  cases hf : factors identity with
  | error r => rw [hf] at h; exact absurd h (by simp [bind, Except.bind])
  | ok f =>
    rw [hf] at h
    cases hsw : shutter_words identity with
    | error r => rw [hsw] at h; exact absurd h (by simp [bind, Except.bind])
    | ok s =>
      rw [hsw] at h
      cases hdu : durations identity.lineage.cells with
      | error r => rw [hdu] at h; exact absurd h (by simp [bind, Except.bind])
      | ok words =>
        rw [hdu] at h
        simp only [bind, Except.bind] at h
        set cells := identity.lineage.cells
        set count := cells.length
        set total := ((List.range count).map fun index => words.getD index 0 *
          ((clipped index count s).2 - (clipped index count s).1)).foldl (· + ·) 0
        split_ifs at h with hz
        have hsig : Significands f := by
          unfold factors at hf
          cases hk : decode (identity.lineage.parameters 5) with
          | none => rw [hk] at hf; simp at hf
          | some v =>
            rw [hk] at hf
            simp only at hf
            split_ifs at hf
            cases h1 : decode identity.direction.1 with
            | none => rw [h1] at hf; simp at hf
            | some a =>
              cases h2 : decode identity.direction.2 with
              | none => rw [h1, h2] at hf; simp at hf
              | some b =>
                rw [h1, h2] at hf
                simp only [Except.ok.injEq] at hf
                subst hf
                exact ⟨decode_mantissa_lt hk, decode_mantissa_lt h1, decode_mantissa_lt h2⟩
        obtain ⟨wl, grid, hgrid⟩ := durations_exact hdu
        have hshut : 0 ≤ s.1 ∧ s.1 ≤ TIME_ONE ∧ 0 ≤ s.2 ∧ s.2 ≤ TIME_ONE ∧
            (count = 1 → s.1 ≤ s.2) := by
          unfold shutter_words at hsw
          split at hsw
          · rename_i o c ho hc
            split_ifs at hsw with hl
            simp only [Except.ok.injEq] at hsw
            subst hsw
            have a := local_time_exact ho
            have b := local_time_exact hc
            refine ⟨a.2.1, a.2.2, b.2.1, b.2.2, fun h1 => ?_⟩
            by_contra hlt
            exact hl ⟨h1, by simp only at hlt ⊢; omega⟩
          · simp at hsw
        have hclip : ∀ c < count, Clipped (clipped c count s) := fun c hc => by
          obtain ⟨a1, a2, b1, b2, one⟩ := hshut
          refine ⟨?_, ?_, ?_⟩ <;> simp only [clipped] <;> split_ifs <;>
            simp only [TIME_ONE] at * <;> try omega
        have wpos : ∀ c < count, 0 ≤ weightOf s words count c := fun c hc => by
          unfold weightOf
          have := (hgrid c hc).2.1
          have := (hclip c hc).ordered
          positivity
        have htotal : total = ((List.range count).map (weightOf s words count)).sum := by
          simp only [total, foldl_add, zero_add]
          rfl
        have hle : ∀ c < count, weightOf s words count c ≤ total := fun c hc => by
          rw [htotal]
          exact List.single_le_sum (fun x hx => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
            exact wpos i (List.mem_range.mp hi)) _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)
        have ht : 0 < total := by
          have : 0 ≤ total := by
            rw [htotal]
            exact List.sum_nonneg fun x hx => by
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
              exact wpos i (List.mem_range.mp hi)
          omega
        have htw : totalWeight s words cells.length = total := rfl
        cases hloop : (entriesOf cells).foldl
            (cell_step f s ((List.range count).map (weightOf s words count)) total count)
            (.ok ⟨fun _ => (0, 0), fun _ _ => (0, 0)⟩) with
        | error r =>
          have : (cells.zipIdx.map fun entry => (entry.2, entry.1)).foldl
              (cell_step f s ((List.range count).map fun index => words.getD index 0 *
                ((clipped index count s).2 - (clipped index count s).1)) total count)
              (.ok ⟨fun _ => (0, 0), fun _ _ => (0, 0)⟩) = .error r := hloop
          rw [this] at h
          exact absurd h (by simp)
        | ok T0 =>
          have : (cells.zipIdx.map fun entry => (entry.2, entry.1)).foldl
              (cell_step f s ((List.range count).map fun index => words.getD index 0 *
                ((clipped index count s).2 - (clipped index count s).1)) total count)
              (.ok ⟨fun _ => (0, 0), fun _ _ => (0, 0)⟩) = .ok T0 := hloop
          rw [this] at h
          simp only [Except.ok.injEq] at h
          refine ⟨f, s, words, T0, ⟨hf, hsw, hdu, hsig, hcount, by rw [htw]; exact ht,
            by rw [htw]; exact htotal, fun entry he => ?_, by rw [htw]; exact hloop, h.symm⟩⟩
          have hc := mem_entriesOf he
          rw [htw]
          exact ⟨hc, hclip entry.1 hc, wpos entry.1 hc, hle entry.1 hc⟩

/-- Soundness of `time_tables`: on success the decoded factors, shutter and durations are
returned by the producer's own checks, and the tables enclose the exact duration-weighted
shutter means of the node-value products at Q62. -/
theorem time_tables_words {identity : Identity} {T : TimeTables} (h : time_tables identity = .ok T) :
    ∃ f s words, factors identity = .ok f ∧ shutter_words identity = .ok s ∧
      durations identity.lineage.cells = .ok words ∧
      (∀ b, InWords 62 (T.mean b) (timeMeanTrue f s words identity.lineage.cells b)) ∧
      (∀ x y, InWords 62 (T.pair x y) (timePairTrue f s words identity.lineage.cells x y)) := by
  obtain ⟨f, s, words, T0, run⟩ := time_tables_run h
  obtain ⟨l1, l2, _⟩ := cell_loop run.significands run.positive (entriesOf identity.lineage.cells) _ T0
    (fun _ => 0) (fun _ _ => 0) run.facts (fun _ => zero_words 62) (fun _ _ _ => zero_words 62)
    (fun _ _ _ => rfl) run.loop
  rw [run.mirror]
  refine ⟨f, s, words, run.factors, run.shutter, run.durations, fun b => ?_, fun x y => ?_⟩
  · have := l1 b
    rw [zero_add] at this
    exact this
  · simp only
    split_ifs with hxy
    · have := l2 x y hxy
      rw [zero_add] at this
      exact this
    · have := l2 y x (le_of_lt (not_le.mp hxy))
      rw [zero_add] at this
      simp only [timePairTrue]
      convert this using 3
      funext entry
      rw [cellPairTrue_symm]

end

end Navier.FreeSurfaceResponse.ExposureMoments

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.ratio_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.ratio_loop

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.ratio_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.ratio_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.amplitude_fold_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.amplitude_fold_error

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.amplitude_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.amplitude_fold

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.mem_amplitude_sites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.mem_amplitude_sites

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.amplitudes_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.amplitudes_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.foldl3_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.foldl3_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.accumulate_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.accumulate_words

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.cellPairTrue_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.cellPairTrue_symm

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.foldl_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.foldl_add

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.mem_entriesOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.mem_entriesOf

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.cell_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.cell_loop

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.time_tables_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.time_tables_run

/-- info: 'Navier.FreeSurfaceResponse.ExposureMoments.time_tables_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponse.ExposureMoments.time_tables_words
