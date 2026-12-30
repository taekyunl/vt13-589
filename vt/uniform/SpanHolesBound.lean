import SpanHolesAll
import SpanHolesCosts
import SpanLedger

namespace VT.SpanHoles
open Del Finset VT.Rounded VT.Light VT.Axis
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def invoice := Span.bill price (get qt) 838 coupon (get ct) 194 tags 100000000

theorem estimate {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) :
    C.card * 100000000 + invoice C ≤ 59263771460 :=
  Span.bound price (get qt) (get st) 838 coupon (get ct) 194 tags 100000000 59263771460
    verified valid cost (groups groupTest) L H

theorem half {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) (h : 589 ≤ C.card)
    {u v : ℕ} (allocation : u+v ≤ invoice C) : min u v ≤ 181885730 := by
  have := estimate L H
  omega
end VT.SpanHoles
#print axioms VT.SpanHoles.estimate
#print axioms VT.SpanHoles.half
