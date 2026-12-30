import RampEnds

namespace VT.Tiles
open Del Finset VT.Normal13 VT.Residual
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

/-- Exchange of a whole layer. Count the blockers in the layer once, even
if many new inputs conflict with the same incumbent. -/
theorem layer_block {P C : Finset Word} (T E : Finset Word)
    (L : C ⊆ P) (H : Correct C) :
    ∃ S ⊆ P, Correct S ∧ C.card ≤ S.card ∧ C ∩ T ⊆ S ∧
      ∀ U ⊆ P, Correct U → U.Nonempty → Disjoint U S →
        Disjoint (blockers S U) T →
        (U ⊆ T ∨ (U ⊆ E ∧ (blockers S U ∩ E).card < U.card)) →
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
  have dis : Disjoint U ((S ∩ E) \ (B ∩ E)) :=
    us.mono_right (sdiff_subset.trans inter_subset_left)
  have sub : U ∪ ((S ∩ E) \ (B ∩ E)) ⊆ R ∩ E := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_inter.mpr ⟨mem_union_left _ h,ue h⟩
    obtain ⟨h,hb⟩ := mem_sdiff.mp h
    obtain ⟨hs',he⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨mem_union_right _ (mem_sdiff.mpr
      ⟨hs',fun h => hb (mem_inter.mpr ⟨h,he⟩)⟩),he⟩
  have lim := (card_le_card sub).trans (second R goodR)
  have inc : B ∩ E ⊆ S ∩ E := fun x hx =>
    mem_inter.mpr ⟨bs (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
  rw [card_union_of_disjoint dis,card_sdiff_of_subset inc] at lim
  change (B ∩ E).card < U.card at be
  omega

/-- Incoming admissible words may displace an arbitrary subset of
the chosen endpoint words, except the protected template words. -/
def NetExpansion (S : Finset Word) : Prop :=
  ∀ U ⊆ ends13, Correct U → Disjoint U S →
    Disjoint (blockers S U ∩ ends13) template →
    (blockers S U ∩ ends13).card < U.card →
    (∀ x ∈ blockers S U \ ends13, wt x = 3 ∨ wt x = 10) ∧
    U.card - (blockers S U ∩ ends13).card < (blockers S U \ ends13).card

theorem net13 {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) :
    ∃ S ⊆ words Bool 13, Correct S ∧ Normal S ∧ C.card ≤ S.card ∧
      Protected S ∧ NetExpansion S := by
  classical
  obtain ⟨W,LW,HW,N,sz,_⟩ := unrestricted13 L H
  obtain ⟨_,hc,T,hp⟩ := table13
  have lt : template ⊆ admissible :=
    fun x hx => mem_filter.mpr ⟨mem_words.mpr (T x hx).1,(T x hx).2.1⟩
  have ht : Correct template := fun x hx w hw => (T x hx).2.2.2 w hw
  have lc : W ⊆ admissible := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨LW hx,?_⟩
    have h := N.2 x hx
    intro he
    rcases mem_union.mp he with h₁|h₂
    · exact h.2.2 h₁
    have no : ∀ k ∈ singles, wt (word13 k) = 1 ∨ wt (word13 k) = 12 := by decide +kernel
    have eq := label_unique (x:=word13 (bits x)) (y:=x) (by simp [word13,mem_words.mp (LW hx)])
      (VT.Normal13.table.2 _ he).1
    rcases eq ▸ no _ h₂ with h₁|h₁
    · exact h.1 h₁
    · exact h.2.1 h₁
  obtain ⟨S,ls,hs,ge,fix,strict⟩ := layer_block template ends13 lc HW
  have len : S ⊆ words Bool 13 := ls.trans (filter_subset _ _)
  have ns : Normal S :=
    ⟨fun b => fix (mem_inter.mpr ⟨N.1 b,hc b⟩),
      fun x hx => allowed (mem_words.mp (len hx)) (mem_filter.mp (ls hx)).2⟩
  refine ⟨S,len,hs,ns,sz.trans ge,?_,?_⟩
  · intro y hy hi
    obtain ⟨x,hx,z,hz,hb⟩ := hp _ hi
    have n : ∀ x ∈ template, ∀ z ∈ ball x, z.length = 12 := by decide +kernel
    have he := label_unique (x:=z) (y:=y) ((n _ hx _ hz).trans hy.symm) hb
    subst y
    by_contra hole
    have out : x ∉ S := fun h => hole ⟨x,h,hz⟩
    have bt : Disjoint (blockers S {x}) template := by
      apply disjoint_left.mpr
      intro v hv vt
      obtain ⟨vs,u,hu,t,tu,tv⟩ := mem_blockers.mp hv
      obtain rfl := mem_singleton.mp hu
      exact out ((ht _ vt _ hx t tv tu) ▸ vs)
    have st := strict {x} (singleton_subset_iff.mpr (lt hx))
      (by intro a ha b h; rw [mem_singleton.mp ha,mem_singleton.mp h]; simp)
      (singleton_nonempty _) (disjoint_singleton_left.mpr out) bt
      (.inl (singleton_subset_iff.mpr hx))
    obtain ⟨p,_,hp⟩ := (T x hx).2.2.1 z hz
    have occ (v : Word) (hv : v ∈ blockers S {x}) : v ∈ S ∧ p ∈ ball v := by
      obtain ⟨vs,u,hu,t,tu,tv⟩ := mem_blockers.mp hv
      obtain rfl := mem_singleton.mp hu
      exact ⟨vs,(hp t tu (fun e => hole ⟨_,vs,e ▸ tv⟩)) ▸ tv⟩
    have one : (blockers S {x}).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      hs _ (occ _ ha).1 _ (occ _ hb).1 p (occ _ ha).2 (occ _ hb).2
    rw [card_singleton] at st
    omega
  intro U eu hu dis safe gain
  have lu : U ⊆ admissible := eu.trans (filter_subset _ _)
  have ne := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) gain)
  have weights (x : Word) (hx : x ∈ blockers S U \ ends13) : wt x = 3 ∨ wt x = 10 := by
    obtain ⟨h,nx⟩ := mem_sdiff.mp hx
    obtain ⟨sx,v,hv,y,hy,hz⟩ := mem_blockers.mp h
    have bad : ¬ (wt x = 2 ∨ wt x = 11) :=
      fun q => nx (mem_filter.mpr ⟨ls sx,q⟩)
    have w := (mem_filter.mp (eu hv)).2
    have ex := ns.2 x sx
    have w₁ := Rise.wt_ball hy
    have w₂ := Rise.wt_ball hz
    omega
  have other : ∀ x ∈ template, wt x ≠ 3 ∧ wt x ≠ 10 := by decide +kernel
  have bt : Disjoint (blockers S U) template := by
    apply disjoint_left.mpr
    intro x hx ht'
    by_cases he : x ∈ ends13
    · exact disjoint_left.mp safe (mem_inter.mpr ⟨hx,he⟩) ht'
    exact (weights x (mem_sdiff.mpr ⟨hx,he⟩)).elim (other x ht').1 (other x ht').2
  have z := strict U lu hu ne dis bt (.inr ⟨eu,gain⟩)
  refine ⟨weights,?_⟩
  have eq := card_sdiff_add_card_inter (blockers S U) ends13
  omega

#print axioms layer_block
#print axioms net13
end VT.Tiles
