import VTLayers

/-! Exact weight and position-sum levels. Indices are signed so there
is no exceptional formula at either end of the line. -/
namespace VT.Level
open Finset Del

def count (n k : ℕ) (s : ℤ) : ℕ :=
  ((words Bool n).filter fun x => wt x = k ∧ (score x : ℤ) = s).card

def cum (n k : ℕ) (j : ℤ) : ℕ :=
  ((words Bool n).filter fun x => wt x = k ∧ (score x : ℤ) ≤ j ∧
    (score x : ℤ) ≡ j [ZMOD (↑k+1 : ℤ)]).card

end VT.Level
