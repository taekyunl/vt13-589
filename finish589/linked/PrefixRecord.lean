import Project589
import RecordEnd

namespace VT.Finish589
open Del Finset
theorem bound_by_record
    (search : ∀ h W, Prefix W h → Record13.covers Record13.archive (Record13.face h W))
    {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) : C.card ≤ 588 := by
  apply Record13.bound_if_exhaustive _ L H
  intro C l c big
  obtain ⟨Z,q,r,_,w,h,t,_⟩ := witness l c big
  refine ⟨Z,q,r,w,h,front (side Z h) h,?_,search h _ (project t)⟩
  exact (filter_subset _ _).trans (filter_subset _ _)
#print axioms bound_by_record
end VT.Finish589
