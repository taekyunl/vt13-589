import WideJump
import WideParityCode

/-! Simultaneous exchanges in the two outer weight ranges. -/
namespace VT.Wide
open Finset Del VT.WideParity VT.Cyclic
variable {n a : ℕ} {S C : Finset Word}

theorem invert_wt (x : Word) : wt (invert x) + wt x = x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change wt ((!b)::invert x) + wt (b::x) = _
    cases b <;> simp [wt] <;> omega

theorem invert_score (x : Word) :
    score (invert x) + score x = ∑ i ∈ range x.length, (i+1) := by
  induction x with
  | nil => simp [score,invert]
  | cons b x ih =>
    have h := invert_wt (b::x)
    change score ((!b)::invert x) + score (b::x) = _
    rw [List.length_cons,sum_range_succ,score,score]
    change wt ((!b)::invert x) + wt (b::x) = x.length+1 at h
    omega

def Match (n r : ℕ) (down : Bool) (x z : Word) : Prop :=
  if down then Up n r (invert x) (invert z) else Up n r x z

theorem match_unique {r : ℕ} {down : Bool} {x x' z : Word}
    (h : Match n r down x z) (h' : Match n r down x' z) : x = x' := by
  cases down
  · exact up_unique h h'
  · simpa using congrArg invert (up_unique (x:=invert x) (x':=invert x') (z:=invert z)
      (n:=n) (r:=r) h h')

def fits (n k r : ℕ) (down : Bool) :=
  let t := if down then n-k else k
  t < r ∧ t+r ≤ n

def hits (n a r : ℕ) (down : Bool) (x : Word) : Prop :=
  if down then score x ≡ a+r [MOD n+1] else score x+r ≡ a [MOD n+1]

def nextWt (k : ℕ) (down : Bool) := if down then k-1 else k+1

theorem match_exists {r : ℕ} {down : Bool} {x : Word} (hx : x.length = n)
    (hf : fits n (wt x) r down) (hh : hits n a r down x) :
    ∃ z ∈ bin n a, Match n r down x z ∧ wt z = nextWt (wt x) down ∧
      ∃ y ∈ ball x, y ∈ ball z := by
  cases down
  · obtain ⟨z,hz,hl,hw,he,hy⟩ := up_exists hx hf.1 hf.2
    exact ⟨z,mem_filter.mpr ⟨mem_words.mpr hl,by rw [he]; exact hh⟩,hz,hw,hy⟩
  · have hw := invert_wt x
    have he : wt (invert x) = n-wt x := by omega
    have hl : (invert x).length = n := by simp [invert,hx]
    obtain ⟨z,hz,hzL,hzW,hzE,y,hxy,hy⟩ := up_exists hl
      (r:=r) (by rw [he]; exact hf.1) (by rw [he]; exact hf.2)
    have hs : score (invert z) + r = score x := by
      have h₁ := invert_score x
      have h₂ := invert_score z
      rw [hx] at h₁
      rw [hzL] at h₂
      omega
    have hd : score (invert z) ≡ a [MOD n+1] :=
      Nat.ModEq.add_right_cancel' r (by rw [hs];exact hh)
    refine ⟨invert z,mem_filter.mpr ⟨mem_words.mpr (by simp [invert,hzL]),hd⟩,
      ?_,?_,invert y,?_,invert_ball hy⟩
    · simpa [Match] using hz
    · have := invert_wt z
      simp only [nextWt,↓reduceIte]
      omega
    · simpa using invert_ball hxy

/-- Each weight may specify its own signed jump. The only bookkeeping
condition is that different input weights aim at different output weights. -/
def Bands (n a : ℕ) (S : Finset Word) : Prop :=
  ∃ (r : ℕ → ℕ) (b : ℕ → Bool),
    (∀ x ∈ S, fits n (wt x) (r (wt x)) (b (wt x)) ∧ hits n a (r (wt x)) (b (wt x)) x) ∧
    ∀ x ∈ S, ∀ y ∈ S, nextWt (wt x) (b (wt x)) = nextWt (wt y) (b (wt y)) → wt x = wt y

theorem band_charge (hL : C ⊆ words Bool n) (hc : Correct C)
    (hsub : S ⊆ C \ bin n a) (h : Bands n a S) :
    S.card ≤ (bin n a \ C).card := by
  obtain ⟨r,b,hf,hi⟩ := h
  have hC (x) (hx : x ∈ S) := (mem_sdiff.mp (hsub hx)).1
  have he (x) (hx : x ∈ S) := match_exists (mem_words.mp (hL (hC x hx)))
    (hf x hx).1 (hf x hx).2
  choose f hmem hdata using he
  apply card_le_card_of_injOn (fun x => if hx : x ∈ S then f x hx else x)
  · intro x hx
    change x ∈ S at hx
    simp only [dif_pos hx]
    refine mem_sdiff.mpr ⟨hmem _ hx,?_⟩
    intro hz
    obtain ⟨y,hy,hy'⟩ := (hdata x hx).2.2
    have heq := hc x (hC x hx) _ hz y hy hy'
    exact (mem_sdiff.mp (hsub hx)).2 (heq.symm ▸ (hmem x hx) : x ∈ bin n a)
  · intro x hx y hy hxy
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [dif_pos hx, dif_pos hy] at hxy
    have heq := hi x hx y hy (((hdata x hx).2.1).symm.trans
      ((congrArg wt hxy).trans (hdata y hy).2.1))
    have h₁ := (hdata x hx).1
    rw [hxy,heq] at h₁
    exact match_unique h₁ (hdata y hy).1

theorem bin_max (n a : ℕ) : (bin n a).card ≤ (zero n).card := by
  apply layer_comparison (filter_subset _ _)
  intro w _ ho
  refine le_trans (card_le_card ?_) (slice_max n w a ho)
  intro x hx
  obtain ⟨h,h'⟩ := mem_filter.mp hx
  exact mem_slice.mpr ⟨mem_words.mp (mem_filter.mp h).1,h',(mem_filter.mp h).2⟩

theorem band_bound (hL : C ⊆ words Bool n) (hc : Correct C) (h : Bands n a (C \ bin n a)) :
    C.card ≤ (zero n).card := by
  have hb := band_charge hL hc (Subset.rfl) h
  have h₁ := card_sdiff_add_card_inter C (bin n a)
  have h₂ := card_sdiff_add_card_inter (bin n a) C
  rw [inter_comm] at h₂
  have hm := bin_max n a
  omega

end VT.Wide
#print axioms VT.Wide.band_bound
#print axioms VT.Wide.band_charge
