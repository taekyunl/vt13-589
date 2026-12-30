import ForgeTiles

namespace VT.Tiles
open Del Finset VT.Normal13 VT.Residual

def template : Finset Word :=
  ({0,8191,3,15,63,511,2047,8188,8176,8128,7680,6144} : Finset ℕ).image word13

def protectedLabels : Finset ℕ :=
  {0,4095,1,3,7,15,31,63,255,511,1023,2047,4094,4092,4088,4080,
    4064,4032,3584,3840,3072,2048}

def admissible := (words Bool 13).filter fun x => bits x ∉ bad

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem table13 :
    template.card = 12 ∧ (∀ b, constant b ∈ template) ∧
    (∀ x ∈ template, x.length = 13 ∧ bits x ∉ bad ∧
      (∀ y ∈ ball x, ∃ v ∈ ball x, ∀ z ∈ ball x, z ≠ y → z = v) ∧
      (∀ w ∈ template, ∀ y ∈ ball x, y ∈ ball w → x = w)) ∧
    (∀ i ∈ protectedLabels, ∃ x ∈ template, ∃ y ∈ ball x, bits y = i) := by
  decide +kernel

def Protected (C : Finset Word) :=
  ∀ y : Word, y.length = 12 → bits y ∈ protectedLabels → Seen C y

theorem protect13 {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C)
    (N : Normal C) :
    ∃ S ⊆ words Bool 13, Correct S ∧ Normal S ∧ C.card ≤ S.card ∧ Protected S := by
  obtain ⟨_,hc,T,hp⟩ := table13
  have lt : template ⊆ admissible :=
    fun x hx => mem_filter.mpr ⟨mem_words.mpr (T x hx).1,(T x hx).2.1⟩
  have ht : Correct template := fun x hx w hw => (T x hx).2.2.2 w hw
  have lc : C ⊆ admissible := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨L hx,?_⟩
    have h := N.2 x hx
    intro he
    rcases mem_union.mp he with h₁|h₂
    · exact h.2.2 h₁
    have no : ∀ k ∈ singles, wt (word13 k) = 1 ∨ wt (word13 k) = 12 := by decide +kernel
    have eq := label_unique (x:=word13 (bits x)) (y:=x) (by simp [word13,mem_words.mp (L hx)])
      (VT.Normal13.table.2 _ he).1
    rcases eq ▸ no _ h₂ with h₁|h₁
    · exact h.1 h₁
    · exact h.2.1 h₁
  obtain ⟨S,ls,hs,hsize,hfix,see⟩ := protect lc H lt ht (by
    intro x hx y hy
    obtain ⟨v,_,hv⟩ := (T x hx).2.2.1 y hy
    exact ⟨v,hv⟩)
  have len : S ⊆ words Bool 13 := ls.trans (filter_subset _ _)
  refine ⟨S,len,hs,⟨fun b => hfix (mem_inter.mpr ⟨N.1 b,hc b⟩),
    fun x hx => allowed (mem_words.mp (len hx)) (mem_filter.mp (ls hx)).2⟩,hsize,?_⟩
  intro y hy hi
  obtain ⟨x,hx,z,hz,hb⟩ := hp _ hi
  have n : ∀ x ∈ template, ∀ z ∈ ball x, z.length = 12 := by decide +kernel
  have he := label_unique (x:=z) (y:=y) ((n _ hx _ hz).trans hy.symm) hb
  exact he ▸ see _ hx _ hz

theorem unrestricted13 {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) :
    ∃ S ⊆ words Bool 13, Correct S ∧ Normal S ∧ C.card ≤ S.card ∧ Protected S := by
  classical
  let F := (words Bool 13).powerset.filter Correct
  have hc : C ∈ F := mem_filter.mpr ⟨mem_powerset.mpr L,H⟩
  obtain ⟨U,hu,m⟩ := exists_max_image F card ⟨C,hc⟩
  obtain ⟨l,h⟩ := mem_filter.mp hu
  have l := mem_powerset.mp l
  have hm := bound_maximal l (le_refl U.card) (fun Z hz hZ =>
    m Z (mem_filter.mpr ⟨mem_powerset.mpr hz,hZ⟩))
  obtain ⟨W,lw,hw,nw,e,_⟩ := normalize_maximal l h hm
  obtain ⟨S,ls,hs,ns,ge,p⟩ := protect13 lw hw nw
  exact ⟨S,ls,hs,ns,(m _ hc).trans (e ▸ ge),p⟩

#print axioms table13
#print axioms protect13
#print axioms unrestricted13
end VT.Tiles
