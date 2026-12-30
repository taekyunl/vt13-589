import WideLift

/-! Two tail ranges including their first boundary weights. -/
namespace VT.Wide
open Del Finset VT.WideParity VT.Grade
variable {C S : Finset Word} {n k r a : ℕ}

def mirror (x : Word) := invert x.reverse
theorem mirror_len (x : Word) : (mirror x).length = x.length := by simp [mirror,invert]
theorem mirror_twice (x : Word) : mirror (mirror x) = x := by
  simp [mirror,invert,List.map_reverse,List.map_map,Function.comp_def]
theorem mirror_wt (x : Word) : wt (mirror x) + wt x = x.length := by
  simpa only [mirror,rev_weight,List.length_reverse] using invert_wt x.reverse
theorem mirror_ball {x y : Word} (h : y ∈ ball x) : mirror y ∈ ball (mirror x) :=
  invert_ball (ball_reverse h)

def mass (n : ℕ) := ∑ i ∈ range n, (i+1)
theorem mirror_score {x : Word} (hx : x.length = n) :
    score (mirror x) ≡ score x + mass n [MOD n+1] := by
  have h := invert_score x.reverse
  rw [List.length_reverse,hx] at h
  have e := VT.Level.score_reverse x
  rw [hx] at e
  apply Nat.ModEq.add_right_cancel' (score x.reverse)
  rw [show score (mirror x) + score x.reverse = mass n from h,
    show score x + mass n + score x.reverse = (n+1)*wt x + mass n by omega]
  exact Nat.ModEq.modulus_mul_add.symm

theorem mirror_charge (hL : C ⊆ words Bool n) (hc : Correct C)
    (hs : S ⊆ C \ bin n a) (hk : k ≤ r) (hr : k+r ≤ n) (hn : 0 < n)
    (h : ∀ x ∈ S, n ≤ wt x + k ∧ score x + r ≡ a [MOD n+1]) :
    S.card ≤ ((bin n a \ C).filter fun z => n ≤ wt z + (k+1)).card := by
  have hC (x) (hx : x ∈ S) := (mem_sdiff.mp (hs hx)).1
  have hl (x) (hx : x ∈ S) := mem_words.mp (hL (hC x hx))
  have he (x) (hx : x ∈ S) :=
    lifted_exists ((mirror_len x).trans (hl x hx)) (k:=k) (by
      have := mirror_wt x
      have := hl x hx
      have := (h x hx).1
      omega) hk hr hn
  choose f hdata using he
  apply card_le_card_of_injOn (fun x => if hx : x ∈ S then mirror (f x hx) else x)
  · intro x hx
    change x ∈ S at hx
    simp only [dif_pos hx]
    obtain ⟨_,hf,hw,he',y,hy,hy'⟩ := hdata x hx
    have ht : mirror (f x hx) ∈ bin n a := by
      refine mem_filter.mpr ⟨mem_words.mpr ((mirror_len _).trans hf),?_⟩
      have eq := (mirror_score ((mirror_len _).trans hf)).symm
      rw [mirror_twice,he'] at eq
      apply Nat.ModEq.add_right_cancel' (mass n)
      apply eq.trans
      have g := (mirror_score (hl x hx)).add_right r
      rw [show score x + mass n + r = score x + r + mass n by omega] at g
      exact g.trans ((h x hx).2.add_right _)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,?_⟩,by have := mirror_wt (f x hx); omega⟩
    intro hz
    have e := hc x (hC x hx) _ hz (mirror y) (by simpa [mirror_twice] using mirror_ball hy)
      (mirror_ball hy')
    exact (mem_sdiff.mp (hs hx)).2 (e.symm ▸ ht : x ∈ bin n a)
  · intro x hx y hy hxy
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [dif_pos hx,dif_pos hy] at hxy
    have h₁ := (hdata x hx).1
    have hf : f x hx = f y hy := by simpa only [mirror_twice] using congrArg mirror hxy
    rw [hf] at h₁
    simpa only [mirror_twice] using congrArg mirror (lifted_unique h₁ (hdata y hy).1)

theorem single_tail (hL : C ⊆ words Bool n) (hc : Correct C)
    (hk : k ≤ r) (hr : k+r ≤ n) (hn : 0 < n)
    (h : ∀ x ∈ C \ bin n a, wt x ≤ k ∧ score x + r ≡ a [MOD n+1]) :
    C.card ≤ (zero n).card := by
  have h₀ := (lift_charge hL hc Subset.rfl hk hr hn h).trans (card_le_card (filter_subset _ _))
  have h₁ := card_sdiff_add_card_inter C (bin n a)
  have h₂ := card_sdiff_add_card_inter (bin n a) C
  rw [inter_comm] at h₂
  have hm := bin_max n a
  omega

theorem both_tails (hL : C ⊆ words Bool n) (hc : Correct C)
    (hk : k ≤ r) (hr : k+r ≤ n) (hn : 2*(k+1) < n)
    (h : ∀ x ∈ C \ bin n a, (wt x ≤ k ∨ n ≤ wt x + k) ∧ score x + r ≡ a [MOD n+1]) :
    C.card ≤ (zero n).card := by
  let S := C \ bin n a
  let U := bin n a \ C
  let L := S.filter fun x => wt x ≤ k
  let R := S \ L
  have hl : L ⊆ S := filter_subset _ _
  have hr' : R ⊆ S := sdiff_subset
  have hp : 0 < n := by omega
  have hL' := lift_charge hL hc hl hk hr hp
    (fun x hx => ⟨(mem_filter.mp hx).2,(h x (hl hx)).2⟩)
  have hR' := mirror_charge hL hc hr' hk hr hp (by
    intro x hx
    exact ⟨(h x (hr' hx)).1.resolve_left (fun e =>
       (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hr' hx,e⟩)),(h x (hr' hx)).2⟩)
  have hd : Disjoint (U.filter fun z => wt z ≤ k+1) (U.filter fun z => n ≤ wt z+(k+1)) := by
    refine disjoint_left.mpr ?_
    intro z h₁ h₂
    have := (mem_filter.mp h₁).2
    have := (mem_filter.mp h₂).2
    omega
  have hh := card_union_of_disjoint hd
  have hb := card_le_card (union_subset (filter_subset (fun z => wt z ≤ k+1) U)
    (filter_subset (fun z => n ≤ wt z+(k+1)) U))
  have e : R.card + L.card = S.card := card_sdiff_add_card_eq_card hl
  have hs : S.card ≤ U.card := by unfold U at *; omega
  have h₁ := card_sdiff_add_card_inter C (bin n a)
  have h₂ := card_sdiff_add_card_inter (bin n a) C
  rw [inter_comm] at h₂
  have hm := bin_max n a
  unfold S U at hs
  omega

end VT.Wide
#print axioms VT.Wide.single_tail
#print axioms VT.Wide.both_tails
