import SpanHolesData
namespace VT.SpanHoles
open Del Finset VT.Rounded VT.Light VT.Axis
set_option maxHeartbeats 700000000
set_option maxRecDepth 65536
set_option linter.style.longLine false
theorem q0 : cube 9 (fun y => test ([false,false,false,false] ++ y)) = 0 := by decide +kernel
theorem q1 : cube 9 (fun y => test ([true,false,false,false] ++ y)) = 0 := by decide +kernel
theorem q2 : cube 9 (fun y => test ([false,true,false,false] ++ y)) = 0 := by decide +kernel
theorem q3 : cube 9 (fun y => test ([true,true,false,false] ++ y)) = 0 := by decide +kernel
theorem q4 : cube 9 (fun y => test ([false,false,true,false] ++ y)) = 0 := by decide +kernel
theorem q5 : cube 9 (fun y => test ([true,false,true,false] ++ y)) = 0 := by decide +kernel
theorem q6 : cube 9 (fun y => test ([false,true,true,false] ++ y)) = 0 := by decide +kernel
theorem q7 : cube 9 (fun y => test ([true,true,true,false] ++ y)) = 0 := by decide +kernel
theorem q8 : cube 9 (fun y => test ([false,false,false,true] ++ y)) = 0 := by decide +kernel
theorem q9 : cube 9 (fun y => test ([true,false,false,true] ++ y)) = 0 := by decide +kernel
theorem q10 : cube 9 (fun y => test ([false,true,false,true] ++ y)) = 0 := by decide +kernel
theorem q11 : cube 9 (fun y => test ([true,true,false,true] ++ y)) = 0 := by decide +kernel
theorem q12 : cube 9 (fun y => test ([false,false,true,true] ++ y)) = 0 := by decide +kernel
theorem q13 : cube 9 (fun y => test ([true,false,true,true] ++ y)) = 0 := by decide +kernel
theorem q14 : cube 9 (fun y => test ([false,true,true,true] ++ y)) = 0 := by decide +kernel
theorem q15 : cube 9 (fun y => test ([true,true,true,true] ++ y)) = 0 := by decide +kernel

private theorem summarize (f : Word → ℕ) (q0 : cube 9 (fun y => f ([false,false,false,false] ++ y)) = 0) (q1 : cube 9 (fun y => f ([true,false,false,false] ++ y)) = 0) (q2 : cube 9 (fun y => f ([false,true,false,false] ++ y)) = 0) (q3 : cube 9 (fun y => f ([true,true,false,false] ++ y)) = 0) (q4 : cube 9 (fun y => f ([false,false,true,false] ++ y)) = 0) (q5 : cube 9 (fun y => f ([true,false,true,false] ++ y)) = 0) (q6 : cube 9 (fun y => f ([false,true,true,false] ++ y)) = 0) (q7 : cube 9 (fun y => f ([true,true,true,false] ++ y)) = 0) (q8 : cube 9 (fun y => f ([false,false,false,true] ++ y)) = 0) (q9 : cube 9 (fun y => f ([true,false,false,true] ++ y)) = 0) (q10 : cube 9 (fun y => f ([false,true,false,true] ++ y)) = 0) (q11 : cube 9 (fun y => f ([true,true,false,true] ++ y)) = 0) (q12 : cube 9 (fun y => f ([false,false,true,true] ++ y)) = 0) (q13 : cube 9 (fun y => f ([true,false,true,true] ++ y)) = 0) (q14 : cube 9 (fun y => f ([false,true,true,true] ++ y)) = 0) (q15 : cube 9 (fun y => f ([true,true,true,true] ++ y)) = 0) : cube 13 f = 0 := by
  have h := VT.Light.join 4 9 f []
  simp only [List.nil_append] at h
  rw [← h]
  change (((((cube 9 (fun y => f ([false,false,false,false] ++ y))) + (cube 9 (fun y => f ([false,false,false,true] ++ y)))) + ((cube 9 (fun y => f ([false,false,true,false] ++ y))) + (cube 9 (fun y => f ([false,false,true,true] ++ y))))) + (((cube 9 (fun y => f ([false,true,false,false] ++ y))) + (cube 9 (fun y => f ([false,true,false,true] ++ y)))) + ((cube 9 (fun y => f ([false,true,true,false] ++ y))) + (cube 9 (fun y => f ([false,true,true,true] ++ y)))))) + ((((cube 9 (fun y => f ([true,false,false,false] ++ y))) + (cube 9 (fun y => f ([true,false,false,true] ++ y)))) + ((cube 9 (fun y => f ([true,false,true,false] ++ y))) + (cube 9 (fun y => f ([true,false,true,true] ++ y))))) + (((cube 9 (fun y => f ([true,true,false,false] ++ y))) + (cube 9 (fun y => f ([true,true,false,true] ++ y)))) + ((cube 9 (fun y => f ([true,true,true,false] ++ y))) + (cube 9 (fun y => f ([true,true,true,true] ++ y))))))) = 0
  rw [q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15]

theorem verified : cube 13 test = 0 := summarize test q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15
end VT.SpanHoles
#print axioms VT.SpanHoles.verified
