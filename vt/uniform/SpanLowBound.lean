import SpanLowAll
import SpanLowCosts
import SpanLedger

namespace VT.SpanLow
open Del Finset VT.Rounded VT.Light VT.Axis
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def invoice := Span.bill price (get qt) 982 coupon (get ct) 200 tags 100000000

theorem estimate {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) :
    C.card * 100000000 + invoice C ≤ 59188925320 :=
  Span.bound price (get qt) (get st) 982 coupon (get ct) 200 tags 100000000 59188925320
    verified valid cost (groups groupTest) L H

theorem half {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) (h : 589 ≤ C.card)
    {u v : ℕ} (allocation : u+v ≤ invoice C) : min u v ≤ 144462660 := by
  have := estimate L H
  omega
end VT.SpanLow
#print axioms VT.SpanLow.estimate
#print axioms VT.SpanLow.half
