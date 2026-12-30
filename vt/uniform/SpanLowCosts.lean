import SpanLowData
namespace VT.SpanLow
open Del Finset VT.Rounded VT.Light VT.Axis
set_option maxHeartbeats 700000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem valid : Fan13.Support.checked (get qt) (get st) 982 = true := by decide +kernel
theorem cost : cube 12 price + Fan13.Support.total (get qt) (get st) 982 + groupCap (get ct) 200 = 59188925320 := by decide +kernel
theorem groupTest : groupsOK (get ct) 200 = true := by decide +kernel
end VT.SpanLow
#print axioms VT.SpanLow.groupTest
