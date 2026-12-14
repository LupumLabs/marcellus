import Max.Arithmetic.DyadicBlock

/-! Raw evaluation lattices on one branch label and one or two jet indices. -/

namespace Max.Arithmetic.DyadicJetPair

open DyadicBlock

set_option autoImplicit false

abbrev PairIndex (n : ℕ) := Fin n × Fin n × Fin 3

def col (n : ℕ) (g U : ℤ) (x z : ℕ) (i : Index n) : ℤ :=
  (x : ℤ) ^ i.1.val * unit g U x z ^ i.2.val

def pair (n : ℕ) (g U : ℤ) (x y z : ℕ) (i : PairIndex n) : ℤ :=
  (x : ℤ) ^ i.1.val * (y : ℤ) ^ i.2.1.val * unit g U (x + y) z ^ i.2.2.val

def A (n : ℕ) (g U : ℤ) :=
  Submodule.span ℤ (Set.range fun p : ℕ × ℕ => col n g U p.1 p.2)

def H (n : ℕ) (g U : ℤ) :=
  Submodule.span ℤ (Set.range fun p : ℕ × ℕ × ℕ => pair n g U p.1 p.2.1 p.2.2)

theorem col_mem (n : ℕ) (g U : ℤ) (x z : ℕ) : col n g U x z ∈ A n g U :=
  Submodule.subset_span ⟨(x, z), rfl⟩

theorem pair_mem (n : ℕ) (g U : ℤ) (x y z : ℕ) : pair n g U x y z ∈ H n g U :=
  Submodule.subset_span ⟨(x, y, z), rfl⟩

end Max.Arithmetic.DyadicJetPair
