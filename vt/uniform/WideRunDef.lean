import WideThree

/-! Count occurrences of a bit with a prescribed number of earlier opposite bits. -/
namespace VT.Wide
open Del Finset

def run (b : Bool) : Word → ℕ → ℕ
  | [], _ => 0
  | c::x, 0 => if c = b then run b x 0 + 1 else 0
  | c::x, i+1 => if c = b then run b x (i+1) else run b x i

end VT.Wide
