import RampLex

namespace VT.Tiles
open Del Finset VT.Normal13 VT.Residual
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def ends13 := admissible.filter fun x => wt x = 2 ∨ wt x = 11

/-- When U contains only admissible inputs of weights two and eleven,
avoidance of the chosen endpoint inputs forces strictly more blockers
at weights three and ten, counted without duplication. -/
def EndExpansion (S : Finset Word) : Prop :=
  ∀ U ⊆ ends13, Correct U → U.Nonempty → Disjoint (blockers S U) ends13 →
    (∀ x ∈ blockers S U, wt x = 3 ∨ wt x = 10) ∧ U.card < (blockers S U).card

theorem representative13 {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) :
    ∃ S ⊆ words Bool 13, Correct S ∧ Normal S ∧ C.card ≤ S.card ∧
      Protected S ∧ EndExpansion S := by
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
  obtain ⟨S,ls,hs,ge,fix,strict⟩ := lex_block template ends13 lc HW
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
  intro U eu hu ne avoid
  have lu : U ⊆ admissible := eu.trans (filter_subset _ _)
  have dis : Disjoint U S := by
    apply disjoint_left.mpr
    intro x hx hs'
    obtain ⟨z,hz⟩ := leftmost (mem_words.mp (len hs'))
    exact disjoint_left.mp avoid (mem_blockers.mpr ⟨hs',x,hx,z,hz,hz⟩) (eu hx)
  have weights (x : Word) (hx : x ∈ blockers S U) : wt x = 3 ∨ wt x = 10 := by
    obtain ⟨sx,v,hv,y,hy,hz⟩ := mem_blockers.mp hx
    have bad : ¬ (wt x = 2 ∨ wt x = 11) :=
      fun h => disjoint_left.mp avoid hx (mem_filter.mpr ⟨ls sx,h⟩)
    have w := (mem_filter.mp (eu hv)).2
    have ex := ns.2 x sx
    have w₁ := Rise.wt_ball hy
    have w₂ := Rise.wt_ball hz
    omega
  have other : ∀ x ∈ template, wt x ≠ 3 ∧ wt x ≠ 10 := by decide +kernel
  have bt : Disjoint (blockers S U) template := by
    apply disjoint_left.mpr
    intro x hx ht'
    exact (weights x hx).elim (other x ht').1 (other x ht').2
  exact ⟨weights,strict U lu hu ne dis bt (.inr ⟨eu,avoid⟩)⟩

#print axioms representative13
end VT.Tiles
