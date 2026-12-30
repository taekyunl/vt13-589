import WideOuter

/-! Permit an independently chosen jump at each prefix weight and
each *entire* frozen suffix. This can mix syndromes at the same weight. -/
namespace VT.Wide
open Del Finset
variable {C S : Finset Word} {n a m : ℕ}

theorem score_suffix (x t : Word) :
    score (x ++ t) = score x + score t + x.length * wt t := by
  induction x with
  | nil => simp [score]
  | cons b x ih =>
    simp only [List.cons_append,score,wt,join_weight,ih,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem ball_suffix {x y : Word} (t : Word) (h : y ∈ ball x) : y ++ t ∈ ball (x ++ t) := by
  obtain ⟨u,v,b,rfl,rfl⟩ := mem_ball.mp h
  exact mem_ball.mpr ⟨u,v++t,b,by simp,by simp⟩

def PrefixRule (n a m : ℕ) (S : Finset Word) : Prop :=
  ∃ r : Word → ℕ → ℕ, ∀ x ∈ S,
    let k := wt (x.take m)
    let d := r (x.drop m) k
    k < d ∧ k+d ≤ m ∧ score x + d ≡ a [MOD n+1]

theorem append_target (x : Word) (hm : m ≤ x.length) {d : ℕ}
    (h₁ : wt (x.take m) < d) (h₂ : wt (x.take m) + d ≤ m) :
    ∃ z : Word, Up m d (x.take m) (z.take m) ∧ z.drop m = x.drop m ∧
      z.length = x.length ∧ wt (z.take m) = wt (x.take m)+1 ∧
      score z = score x + d ∧ ∃ y ∈ ball x, y ∈ ball z := by
  have ht : (x.take m).length = m := by simp [min_eq_left hm]
  obtain ⟨u,hu,hl,hw,he,y,hy,hy'⟩ := up_exists ht h₁ h₂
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

theorem prefix_charge (hl : m ≤ n) (hL : C ⊆ words Bool n) (hc : Correct C)
    (hs : S ⊆ C \ bin n a) (h : PrefixRule n a m S) :
    S.card ≤ (bin n a \ C).card := by
  obtain ⟨r,hr⟩ := h
  have hC (x) (hx : x ∈ S) := (mem_sdiff.mp (hs hx)).1
  have hlen (x) (hx : x ∈ S) := mem_words.mp (hL (hC x hx))
  have he (x) (hx : x ∈ S) := append_target (m:=m) x
    (by rw [hlen x hx];exact hl) (hr x hx).1 (hr x hx).2.1
  choose f hdata using he
  apply card_le_card_of_injOn (fun x => if hx : x ∈ S then f x hx else x)
  · intro x hx
    change x ∈ S at hx
    simp only [dif_pos hx]
    obtain ⟨_,_,hf,_,hs',y,hy,hy'⟩ := hdata x hx
    have ht : f x hx ∈ bin n a := mem_filter.mpr
      ⟨mem_words.mpr (hf.trans (hlen x hx)), by rw [hs'];exact (hr x hx).2.2⟩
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
    rw [hxy,hw'] at hw
    rw [hxy,← ht,← Nat.succ.inj hw] at h₁
    have h3 := up_unique h₁ h₂
    exact (List.take_append_drop m x).symm.trans
      ((congrArg₂ List.append h3 ht.symm).trans (List.take_append_drop m y))

theorem prefix_bound (hl : m ≤ n) (hL : C ⊆ words Bool n) (hc : Correct C)
    (h : PrefixRule n a m (C \ bin n a)) : C.card ≤ (zero n).card := by
  have hb := prefix_charge hl hL hc (Subset.rfl) h
  have h₁ := card_sdiff_add_card_inter C (bin n a)
  have h₂ := card_sdiff_add_card_inter (bin n a) C
  rw [inter_comm] at h₂
  have hm := bin_max n a
  omega

end VT.Wide
#print axioms VT.Wide.prefix_bound
