import SpanTailData
namespace VT.SpanTail
open Del Finset VT.Rounded VT.Light VT.Axis
set_option maxHeartbeats 700000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem valid : Fan13.Support.checked (get qt) (get st) 926 = true := by decide +kernel
theorem cost : cube 12 price + Fan13.Support.total (get qt) (get st) 926 + groupCap (get ct) 224 = 59233594852 := by decide +kernel
theorem groupTest : groupsOK (get ct) 224 = true := by decide +kernel
end VT.SpanTail
#print axioms VT.SpanTail.groupTest
