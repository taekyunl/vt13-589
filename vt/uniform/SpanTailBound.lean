import SpanTailAll
import SpanTailCosts
import SpanLedger

namespace VT.SpanTail
open Del Finset VT.Rounded VT.Light VT.Axis
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def invoice := Span.bill price (get qt) 926 coupon (get ct) 224 tags 100000000

theorem estimate {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) :
    C.card * 100000000 + invoice C ≤ 59233594852 :=
  Span.bound price (get qt) (get st) 926 coupon (get ct) 224 tags 100000000 59233594852
    verified valid cost (groups groupTest) L H

theorem half {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) (h : 589 ≤ C.card)
    {u v : ℕ} (allocation : u+v ≤ invoice C) : min u v ≤ 166797426 := by
  have := estimate L H
  omega
end VT.SpanTail
#print axioms VT.SpanTail.estimate
#print axioms VT.SpanTail.half
