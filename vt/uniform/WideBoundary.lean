import WideBoth
/-! A sufficient condition involving only a prefix of each incoming word. -/
namespace VT.Wide
open Del Finset
variable {C S : Finset Word} {n a m : ℕ}

theorem append_lifted (x : Word) (hm : m ≤ x.length) {d k : ℕ}
    (h₁ : wt (x.take m) ≤ k) (hk : k ≤ d) (h₂ : k + d ≤ m) (hm' : 0 < m) :
    ∃ z : Word, Lifted m d k (x.take m) (z.take m) ∧ z.drop m = x.drop m ∧
      z.length = x.length ∧ wt (z.take m) ≤ k+1 ∧
      score z = score x + d ∧ ∃ y ∈ ball x, y ∈ ball z := by
  have ht : (x.take m).length = m := by simp [min_eq_left hm]
  obtain ⟨u,hu,hl,hw,he,y,hy,hy'⟩ := lifted_exists ht h₁ hk h₂ hm'
  refine ⟨u ++ x.drop m, ?_⟩
  have htake : (u ++ x.drop m).take m = u := by
    simpa only [hl] using List.take_left (l₁:=u) (l₂:=x.drop m)
  have hdrop : (u ++ x.drop m).drop m = x.drop m := by
    simpa only [hl] using List.drop_left (l₁:=u) (l₂:=x.drop m)
  rw [htake]
  refine ⟨hu,hdrop,by simp [hl]; omega,hw,?_,y ++ x.drop m,?_,ball_suffix _ hy'⟩
  · have e := score_suffix (x.take m) (x.drop m)
    rw [List.take_append_drop,ht] at e
    rw [score_suffix,he,hl]
    omega
  · simpa using ball_suffix (x.drop m) hy

theorem lifted_prefix_charge {d k : ℕ} (hl : m ≤ n) (hL : C ⊆ words Bool n) (hc : Correct C)
    (hs : S ⊆ C \ bin n a) (hk : k ≤ d) (hd : k+d ≤ m) (hm : 0 < m)
    (h : ∀ x ∈ S, wt (x.take m) ≤ k ∧ score x + d ≡ a [MOD n+1]) :
    S.card ≤ (bin n a \ C).card := by
  have hC (x) (hx : x ∈ S) := (mem_sdiff.mp (hs hx)).1
  have hlen (x) (hx : x ∈ S) := mem_words.mp (hL (hC x hx))
  have he (x) (hx : x ∈ S) := append_lifted (m:=m) x
    (by rw [hlen x hx];exact hl) (h x hx).1 hk hd hm
  choose f hdata using he
  apply card_le_card_of_injOn (fun x => if hx : x ∈ S then f x hx else x)
  · intro x hx
    change x ∈ S at hx
    simp only [dif_pos hx]
    obtain ⟨_,_,hf,_,hs',y,hy,hy'⟩ := hdata x hx
    have ht : f x hx ∈ bin n a := mem_filter.mpr
      ⟨mem_words.mpr (hf.trans (hlen x hx)), by rw [hs'];exact (h x hx).2⟩
    refine mem_sdiff.mpr ⟨ht,?_⟩
    intro hz
    have e := hc x (hC x hx) _ hz y hy hy'
    exact (mem_sdiff.mp (hs hx)).2 (e.symm ▸ ht : x ∈ bin n a)
  · intro x hx y hy hxy
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [dif_pos hx,dif_pos hy] at hxy
    obtain ⟨h₁,ht,_,hw,_⟩ := hdata x hx
    obtain ⟨h₂,ht',_,hw',_⟩ := hdata y hy
    rw [hxy,ht'] at ht
    rw [hxy] at h₁
    have h3 := lifted_unique h₁ h₂
    exact (List.take_append_drop m x).symm.trans
      ((congrArg₂ List.append h3 ht.symm).trans (List.take_append_drop m y))

theorem lifted_prefix_bound {d k : ℕ} (hl : m ≤ n) (hL : C ⊆ words Bool n) (hc : Correct C)
    (hk : k ≤ d) (hd : k+d ≤ m) (hm : 0 < m)
    (h : ∀ x ∈ C \ bin n a, wt (x.take m) ≤ k ∧ score x + d ≡ a [MOD n+1]) : C.card ≤ (zero n).card := by
  have hb := lifted_prefix_charge hl hL hc (Subset.rfl) hk hd hm h
  have h₁ := card_sdiff_add_card_inter C (bin n a)
  have h₂ := card_sdiff_add_card_inter (bin n a) C
  rw [inter_comm] at h₂
  have hmax := bin_max n a
  omega

theorem short_block {r : ℕ} (hr : 0 < r) (hn : 2*r ≤ n)
    (hL : C ⊆ words Bool n) (hc : Correct C)
    (h : ∀ x ∈ C \ bin n a, wt (x.take (2*r)) ≤ r ∧ score x + r ≡ a [MOD n+1]) :
    C.card ≤ (zero n).card :=
  lifted_prefix_bound hn hL hc (le_refl r) (by omega) (by omega) h

end VT.Wide
#print axioms VT.Wide.lifted_prefix_bound
#print axioms VT.Wide.short_block
