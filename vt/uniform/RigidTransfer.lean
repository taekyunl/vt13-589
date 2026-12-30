import RigidNormalize

/-! For arbitrary codes, inserting an absent constant can cost a hole.
The cardinality gain covers this loss on every subset of the outputs. -/
namespace VT.Normal13
open Del Finset
variable {C : Finset Word}

def Safe (C : Finset Word) : Prop :=
  ∀ b : Bool, ∀ x ∈ C, flat b ∈ ball x → x = constant b

def Clean (C : Finset Word) : Prop :=
  C ⊆ words Bool 13 ∧ Correct C ∧ Safe C ∧ ∀ x ∈ C, bits x ∉ bad

theorem clean_image (L : C ⊆ words Bool 13) (H : Correct C) : Clean (C.image shrink) := by
  refine ⟨image_length L,image_correct L H,?_,?_⟩
  · intro b x hx hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact shrink_constant ((shrink_info (mem_words.mp (L hz))).2.2 hy)
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (shrink_info (mem_words.mp (L hz))).2.1

theorem clean_constant (h : Clean C) (b : Bool) : Clean (insert (constant b) C) := by
  obtain ⟨L,H,hs,hb⟩ := h
  have hl : (constant b).length = 13 := by simp [constant]
  refine ⟨insert_subset (mem_words.mpr hl) L,?_,?_,?_⟩
  · intro x hx z hz y hy hy'
    rcases mem_insert.mp hx with rfl|h₁ <;> rcases mem_insert.mp hz with rfl|h₂
    · rfl
    · exact (hs b _ h₂ (((extreme b).1 y hy) ▸ hy')).symm
    · exact hs b _ h₁ (((extreme b).1 y hy') ▸ hy)
    · exact H _ h₁ _ h₂ _ hy hy'
  · intro d x hx hy
    rcases mem_insert.mp hx with he|hx
    · subst x
      have e := (extreme b).1 _ hy
      have hdb : d = b := by simpa [flat] using congrArg List.head? e
      rw [hdb]
    · exact hs d x hx hy
  · intro x hx
    rcases mem_insert.mp hx with he|hx
    · subst x
      have he := (shrink_info hl).2.1
      rw [shrink_constant (flat_mem b)] at he
      exact he
    · exact hb x hx

theorem hole_step (C U : Finset Word) (b : Bool) :
    C.card + (missing 12 C ∩ U).card ≤
      (insert (constant b) C).card + (missing 12 (insert (constant b) C) ∩ U).card := by
  by_cases hb : constant b ∈ C
  · rw [insert_eq_of_mem hb]
  have sub : missing 12 C ∩ U ⊆ insert (flat b) (missing 12 (insert (constant b) C) ∩ U) := by
    intro y hy
    obtain ⟨hm,hu⟩ := mem_inter.mp hy
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hm
    by_cases he : y = flat b
    · exact mem_insert.mpr (Or.inl he)
    refine mem_insert_of_mem (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hl,?_⟩,hu⟩)
    intro hh
    obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hh
    rcases mem_insert.mp hx with rfl|hx
    · exact he ((extreme b).1 y hxy)
    · exact hn (mem_biUnion.mpr ⟨x,hx,hxy⟩)
  have hh := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_insert_of_notMem hb]
  omega

def normalize (C : Finset Word) :=
  insert (constant true) (insert (constant false) (C.image shrink))

theorem transfer (L : C ⊆ words Bool 13) (H : Correct C) :
    normalize C ⊆ words Bool 13 ∧ Correct (normalize C) ∧ Normal (normalize C) ∧
    C.card ≤ (normalize C).card ∧ (normalize C).card ≤ C.card+2 ∧
    ∀ U : Finset Word, C.card + (missing 12 C ∩ U).card ≤
      (normalize C).card + (missing 12 (normalize C) ∩ U).card := by
  have hc : Clean (normalize C) :=
    clean_constant (clean_constant (clean_image L H) false) true
  have hh := image_size L H
  refine ⟨hc.1,hc.2.1,⟨?_,?_⟩,?_,?_,?_⟩
  · intro b
    cases b <;> simp [normalize]
  · intro x hx
    exact allowed (mem_words.mp (hc.1 hx)) (hc.2.2.2 x hx)
  · rw [← hh]
    exact card_le_card (Subset.trans (subset_insert _ _) (subset_insert _ _))
  · unfold normalize
    have h₁ := card_insert_le (constant false) (C.image shrink)
    have h₂ := card_insert_le (constant true) (insert (constant false) (C.image shrink))
    omega
  · intro U
    have hs : missing 12 C ∩ U ⊆ missing 12 (C.image shrink) ∩ U :=
      inter_subset_inter (image_holes L) (Subset.refl U)
    have hu := Nat.add_le_add_left (card_le_card hs) C.card
    apply le_trans hu
    have ht := hole_step (C.image shrink) U false
    rw [hh] at ht
    exact ht.trans (hole_step _ U true)

theorem transfer_total (L : C ⊆ words Bool 13) (H : Correct C) :
    C.card + (missing 12 C).card ≤ (normalize C).card + (missing 12 (normalize C)).card := by
  have h := (transfer L H).2.2.2.2.2 (words Bool 12)
  rw [inter_eq_left.mpr (show missing 12 C ⊆ words Bool 12 from sdiff_subset),
      inter_eq_left.mpr (show missing 12 (normalize C) ⊆ words Bool 12 from sdiff_subset)] at h
  exact h

#print axioms transfer
#print axioms transfer_total
end VT.Normal13
