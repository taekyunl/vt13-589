import RecordT0
import RecordT1
import RecordT2
import RecordT3
import RecordT5
import RecordT6
import RecordT8
import RecordT9
import RecordT11
import RecordT12
import RecordT13
namespace VT.Record13
open Finset Del
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def archive := ((((((((((((RecordT0.listLow0 ++ RecordT0.listWitB) ++ RecordT1.listLow1) ++ RecordT2.listLow2) ++ RecordT2.listWitA) ++ RecordT3.listLow3) ++ RecordT5.listLow5) ++ RecordT6.listLow6) ++ RecordT8.listLow8) ++ RecordT9.listLow9) ++ RecordT11.listLow11) ++ RecordT12.listLow12) ++ RecordT13.listLow13)
theorem count_archive : archive.length = 443 := by decide +kernel
theorem recorded : ∀ C ⊆ words Bool 13, Correct C → covers archive C → C.card ≤ 586 :=
  (Record13.append (Record13.append (Record13.append (Record13.append (Record13.append (Record13.append (Record13.append (Record13.append (Record13.append (Record13.append (Record13.append (Record13.append RecordT0.uLow0 RecordT0.uWitB) RecordT1.uLow1) RecordT2.uLow2) RecordT2.uWitA) RecordT3.uLow3) RecordT5.uLow5) RecordT6.uLow6) RecordT8.uLow8) RecordT9.uLow9) RecordT11.uLow11) RecordT12.uLow12) RecordT13.uLow13)

theorem monotone {C W : Finset Word} (sub : W ⊆ C) {book : List (List ℕ)}
    (m : covers book W) : covers book C := by
  obtain ⟨r,h,u⟩ := m
  exact ⟨r,h,fun i hi => (image_mono bits sub) (u i hi)⟩

#print axioms count_archive
#print axioms recorded
end VT.Record13
