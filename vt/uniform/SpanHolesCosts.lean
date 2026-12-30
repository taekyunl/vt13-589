import SpanHolesData
namespace VT.SpanHoles
open Del Finset VT.Rounded VT.Light VT.Axis
set_option maxHeartbeats 700000000
set_option maxRecDepth 65536
set_option linter.style.longLine false

theorem valid : Fan13.Support.checked (get qt) (get st) 838 = true := by decide +kernel
theorem cost : cube 12 price + Fan13.Support.total (get qt) (get st) 838 + groupCap (get ct) 194 = 59263771460 := by decide +kernel
theorem groupTest : groupsOK (get ct) 194 = true := by decide +kernel
end VT.SpanHoles
#print axioms VT.SpanHoles.groupTest
