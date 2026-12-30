import RigidNormalize

/- If a packing is chosen to maximize overlap with a fixed packing, all
   tiles with at most two outputs in the latter are covered. -/
namespace VT.Tiles
open Del Finset

def Seen (S : Finset Word) (y : Word) := ∃ x ∈ S, y ∈ ball x

theorem protect {P C T : Finset Word}
    (L : C ⊆ P) (H : Correct C) (lt : T ⊆ P) (ht : Correct T)
    (small : ∀ x ∈ T, ∀ y ∈ ball x, ∃ v, ∀ z ∈ ball x, z ≠ y → z = v) :
    ∃ S ⊆ P, Correct S ∧ C.card ≤ S.card ∧ C ∩ T ⊆ S ∧
      ∀ x ∈ T, ∀ y ∈ ball x, Seen S y := by
  classical
  let F := P.powerset.filter fun S => Correct S ∧ C.card ≤ S.card ∧ C ∩ T ⊆ S
  have ini : C ∈ F := mem_filter.mpr ⟨mem_powerset.mpr L,H,le_rfl,inter_subset_left⟩
  obtain ⟨S,hs,best⟩ := exists_max_image F (fun S => (S ∩ T).card) ⟨C,ini⟩
  obtain ⟨ls,hc,sz,fix⟩ := mem_filter.mp hs
  have ls := mem_powerset.mp ls
  refine ⟨S,ls,hc,sz,fix,?_⟩
  intro x hx y hy
  by_contra hole
  obtain ⟨v,hv⟩ := small x hx y hy
  have out : x ∉ S := fun he => hole ⟨x,he,hy⟩
  let U := S.filter fun t => v ∈ ball t ∧ t ∉ T
  let R := insert x (S \ U)
  have one : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha',_⟩ := mem_filter.mp ha
    obtain ⟨hb,hb',_⟩ := mem_filter.mp hb
    exact hc _ ha _ hb v ha' hb'
  have sub : S ∩ T ⊆ R := by
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_inter.mp ha
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨ha,fun hu => (mem_filter.mp hu).2.2 ha'⟩)
  have avoid : ∀ a ∈ S \ U, ∀ z ∈ ball x, z ∈ ball a → False := by
    intro a ha z hz ha'
    obtain ⟨ha,hu⟩ := mem_sdiff.mp ha
    have ne : z ≠ y := fun e => hole ⟨a,ha,e ▸ ha'⟩
    have nz : a ∉ T := fun at' => out (ht _ hx _ at' z hz ha' ▸ ha)
    exact hu (mem_filter.mpr ⟨ha,hv z hz ne ▸ ha',nz⟩)
  have good : R ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset (lt hx) (sdiff_subset.trans ls)),?_,?_,?_⟩
    · intro a ha b hb z hz hz'
      rcases mem_insert.mp ha with rfl|h₁ <;> rcases mem_insert.mp hb with rfl|h₂
      · rfl
      · exact (avoid _ h₂ z hz hz').elim
      · exact (avoid _ h₁ z hz' hz).elim
      · exact hc _ (mem_sdiff.mp h₁).1 _ (mem_sdiff.mp h₂).1 z hz hz'
    · have un : x ∉ S \ U := fun h => out (mem_sdiff.mp h).1
      have su : U ⊆ S := filter_subset _ _
      rw [show R = insert x (S \ U) from rfl,card_insert_of_notMem un,card_sdiff_of_subset su]
      omega
    · intro a ha
      exact sub (mem_inter.mpr ⟨fix ha,(mem_inter.mp ha).2⟩)
  have strict : S ∩ T ⊂ R ∩ T := by
    refine ⟨fun a ha => mem_inter.mpr ⟨sub ha,(mem_inter.mp ha).2⟩,?_⟩
    exact fun h => out (mem_inter.mp (h (mem_inter.mpr ⟨mem_insert_self _ _,hx⟩))).1
  exact Nat.not_lt_of_ge (best R good) (card_lt_card strict)

#print axioms protect
end VT.Tiles
