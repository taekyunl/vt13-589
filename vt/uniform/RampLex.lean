import ForgeEdge
import RiseSlot

namespace VT.Tiles
open Del Finset
set_option maxHeartbeats 5000000

noncomputable def blockers (S U : Finset Word) : Finset Word := by
  classical
  exact S.filter fun x => ∃ z ∈ U, ∃ y ∈ ball z, y ∈ ball x

theorem mem_blockers {S U : Finset Word} {x : Word} :
    x ∈ blockers S U ↔ x ∈ S ∧ ∃ z ∈ U, ∃ y ∈ ball z, y ∈ ball x := by
  classical
  exact mem_filter

/-- First maximize overlap with T, then with E. Any nonempty family
of incoming words satisfying either improvement test needs a strict
surplus of distinct selected blockers. -/
theorem lex_block {P C : Finset Word} (T E : Finset Word)
    (L : C ⊆ P) (H : Correct C) :
    ∃ S ⊆ P, Correct S ∧ C.card ≤ S.card ∧ C ∩ T ⊆ S ∧
      ∀ U ⊆ P, Correct U → U.Nonempty → Disjoint U S →
        Disjoint (blockers S U) T →
        (U ⊆ T ∨ (U ⊆ E ∧ Disjoint (blockers S U) E)) →
        U.card < (blockers S U).card := by
  classical
  let F := P.powerset.filter fun S => Correct S ∧ C.card ≤ S.card ∧ C ∩ T ⊆ S
  have ini : C ∈ F := mem_filter.mpr ⟨mem_powerset.mpr L,H,le_rfl,inter_subset_left⟩
  obtain ⟨A,ha,best⟩ := exists_max_image F (fun S => (S ∩ T).card) ⟨C,ini⟩
  let G := F.filter fun S => (A ∩ T).card ≤ (S ∩ T).card
  have goodA : A ∈ G := mem_filter.mpr ⟨ha,le_rfl⟩
  obtain ⟨S,hs,second⟩ := exists_max_image G (fun S => (S ∩ E).card) ⟨A,goodA⟩
  obtain ⟨hf,top⟩ := mem_filter.mp hs
  obtain ⟨ls,hc,sz,fix⟩ := mem_filter.mp hf
  have ls := mem_powerset.mp ls
  refine ⟨S,ls,hc,sz,fix,?_⟩
  intro U lu hu ne us bt goal
  by_contra! le
  let B := blockers S U
  let R := U ∪ (S \ B)
  have bs : B ⊆ S := fun x hx => (mem_blockers.mp hx).1
  have keep (D : Finset Word) (db : Disjoint B D) : S ∩ D ⊆ R ∩ D := by
    intro x hx
    obtain ⟨hx,hd⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_union_right _ (mem_sdiff.mpr
      ⟨hx,fun hit => disjoint_left.mp db hit hd⟩),hd⟩
  have valid : R ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset lu (sdiff_subset.trans ls)),?_,?_,?_⟩
    · intro a ha b hb y hy hz
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · exact hu _ ha _ hb _ hy hz
      · exact ((mem_sdiff.mp hb).2
          (mem_blockers.mpr ⟨(mem_sdiff.mp hb).1,a,ha,y,hy,hz⟩)).elim
      · exact ((mem_sdiff.mp ha).2
          (mem_blockers.mpr ⟨(mem_sdiff.mp ha).1,b,hb,y,hz,hy⟩)).elim
      · exact hc _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hb).1 y hy hz
    · have dis : Disjoint U (S \ B) := us.mono_right sdiff_subset
      rw [show R = U ∪ (S \ B) from rfl,card_union_of_disjoint dis,card_sdiff_of_subset bs]
      change B.card ≤ U.card at le
      omega
    · intro x hx
      exact (mem_inter.mp (keep T bt (mem_inter.mpr ⟨fix hx,(mem_inter.mp hx).2⟩))).1
  have strict (D : Finset Word) (db : Disjoint B D) (ud : U ⊆ D) :
      (S ∩ D).card < (R ∩ D).card := by
    apply card_lt_card
    refine ⟨keep D db,?_⟩
    obtain ⟨x,hx⟩ := ne
    exact fun h => disjoint_left.mp us hx
      (mem_inter.mp (h (mem_inter.mpr ⟨mem_union_left _ hx,ud hx⟩))).1
  rcases goal with ut|⟨ue,be⟩
  · exact Nat.not_lt_of_ge ((best _ valid).trans top) (strict T bt ut)
  have goodR : R ∈ G := mem_filter.mpr ⟨valid,top.trans (card_le_card (keep T bt))⟩
  exact Nat.not_lt_of_ge (second R goodR) (strict E be ue)

#print axioms lex_block
end VT.Tiles
