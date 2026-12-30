import RigidNormal

/-! Normalization preserves cardinality and can only enlarge the set of holes
when both constant outputs are already covered. -/
namespace VT.Normal13
open Del Finset

def Normal (C : Finset Word) : Prop :=
  (∀ b, constant b ∈ C) ∧
  (∀ x ∈ C, wt x ≠ 1 ∧ wt x ≠ 12 ∧ bits x ∉ forbidden)

def Saturated (C : Finset Word) : Prop :=
  ∀ b, ∃ x ∈ C, flat b ∈ ball x

def InsertionMaximal (C : Finset Word) : Prop :=
  ∀ x : Word, x.length = 13 → Correct (insert x C) → x ∈ C

variable {C : Finset Word}

theorem leftmost {x : Word} (h : x.length = 13) : ∃ y, y ∈ ball x := by
  cases x with
  | nil => simp at h
  | cons b x => exact ⟨x,left b x⟩

theorem flat_mem (b : Bool) : flat b ∈ ball (constant b) := by
  obtain ⟨y,hy⟩ := leftmost (x:=constant b) (by simp [constant])
  exact ((extreme b).1 y hy) ▸ hy

theorem maximal_saturated (H : Correct C) (hm : InsertionMaximal C) :
    Saturated C := by
  intro b
  by_contra! he
  have h : Correct (insert (constant b) C) := by
    intro x hx z hz y hy hy'
    rcases mem_insert.mp hx with rfl|h₁ <;> rcases mem_insert.mp hz with rfl|h₂
    · rfl
    · exact (he _ h₂ (((extreme b).1 y hy) ▸ hy')).elim
    · exact (he _ h₁ (((extreme b).1 y hy') ▸ hy)).elim
    · exact H _ h₁ _ h₂ _ hy hy'
  exact he _ (hm _ (by simp [constant]) h) (flat_mem b)

theorem bound_maximal {m : ℕ} (L : C ⊆ words Bool 13) (hc : m ≤ C.card)
    (h : ∀ Z : Finset Word, Z ⊆ words Bool 13 → Correct Z → Z.card ≤ m) :
    InsertionMaximal C := by
  intro x hx he
  by_contra hn
  have hu := h _ (insert_subset (mem_words.mpr hx) L) he
  rw [card_insert_of_notMem hn] at hu
  omega

theorem image_size (L : C ⊆ words Bool 13) (H : Correct C) :
    (C.image shrink).card = C.card := by
  apply card_image_of_injOn
  intro x hx z hz he
  have h₁ := shrink_info (mem_words.mp (L hx))
  have h₂ := shrink_info (mem_words.mp (L hz))
  obtain ⟨y,hy⟩ := leftmost h₁.1
  exact H x hx z hz y (h₁.2.2 hy) (h₂.2.2 (he ▸ hy))

theorem image_correct (L : C ⊆ words Bool 13) (H : Correct C) :
    Correct (C.image shrink) := by
  intro x hx z hz y hy hy'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact congrArg shrink (H _ hu _ hv y ((shrink_info (mem_words.mp (L hu))).2.2 hy)
    ((shrink_info (mem_words.mp (L hv))).2.2 hy'))

theorem image_length (L : C ⊆ words Bool 13) : C.image shrink ⊆ words Bool 13 := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact mem_words.mpr (shrink_info (mem_words.mp (L hz))).1

theorem image_holes (L : C ⊆ words Bool 13) :
    missing 12 C ⊆ missing 12 (C.image shrink) := by
  intro y hy
  obtain ⟨hl,h⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨hl,fun he => h ?_⟩
  obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact mem_biUnion.mpr ⟨u,hu,(shrink_info (mem_words.mp (L hu))).2.2 hxy⟩

theorem allowed {x : Word} (hl : x.length = 13) (hb : bits x ∉ bad) :
    wt x ≠ 1 ∧ wt x ≠ 12 ∧ bits x ∉ forbidden := by
  have hx (h : wt x = 1 ∨ wt x = 12) : False :=
    hb (mem_union_right _ (all_singles hl h))
  exact ⟨fun h => hx (.inl h),fun h => hx (.inr h),fun h => hb (mem_union_left _ h)⟩

theorem image_normal (L : C ⊆ words Bool 13) (h : Saturated C) :
    Normal (C.image shrink) := by
  constructor
  · intro b
    obtain ⟨x,hx,hy⟩ := h b
    exact mem_image.mpr ⟨x,hx,shrink_constant hy⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have h := shrink_info (mem_words.mp (L hz))
    exact allowed h.1 h.2.1

theorem normalize_maximal (L : C ⊆ words Bool 13) (H : Correct C)
    (hm : InsertionMaximal C) :
    ∃ Z : Finset Word, Z ⊆ words Bool 13 ∧ Correct Z ∧ Normal Z ∧
      Z.card = C.card ∧ missing 12 C ⊆ missing 12 Z :=
  ⟨C.image shrink,image_length L,image_correct L H,
    image_normal L (maximal_saturated H hm),image_size L H,image_holes L⟩

theorem normalize591 (L : C ⊆ words Bool 13) (H : Correct C)
    (hc : 591 ≤ C.card)
    (hb : ∀ Z : Finset Word, Z ⊆ words Bool 13 → Correct Z → Z.card ≤ 591) :
    ∃ Z : Finset Word, Z ⊆ words Bool 13 ∧ Correct Z ∧ Normal Z ∧
      Z.card = C.card ∧ missing 12 C ⊆ missing 12 Z :=
  normalize_maximal L H (bound_maximal L hc hb)

#print axioms normalize_maximal
#print axioms normalize591
end VT.Normal13
