import WidePrefix
/-! Lifting a word by a parity bit allows one extra weight, including
the middle weight at even lengths. The bit on the target is recoverable. -/
namespace VT.Wide
open Del Finset

theorem drop_common {x y : Word} {b : Bool} (hne : x ≠ [])
    (h : y ∈ ball (b :: x)) : y.tail ∈ ball x := by
  obtain ⟨u,v,c,he,rfl⟩ := mem_ball.mp h
  cases u with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at he
    rw [← he.2]
    cases x with
    | nil => contradiction
    | cons d z => exact left d z
  | cons d u =>
    simp only [List.cons_append,List.cons.injEq] at he
    exact mem_ball.mpr ⟨u,v,c,he.2,rfl⟩

def pad (k : ℕ) (x : Word) := decide (wt x % 2 ≠ k % 2) :: x

lemma pad_parity (k : ℕ) (x : Word) : wt (pad k x) % 2 = k % 2 := by
  by_cases h : wt x % 2 = k % 2 <;> simp [pad,wt,h]
  omega

lemma pad_limit {k : ℕ} {x : Word} (h : wt x ≤ k) : wt (pad k x) ≤ k := by
  by_cases he : wt x % 2 = k % 2 <;> simp [pad,wt,he] <;> omega

lemma pad_recovers {k : ℕ} {x : Word} {b : Bool}
    (h : wt (b::x) % 2 = k % 2) : pad k x = b::x := by
  cases b <;> simp [pad,wt] at h ⊢ <;> omega

def Lifted (n r k : ℕ) (x z : Word) :=
  Up (n+1) (r+1) (pad k x) (pad (k+1) z)

theorem lifted_unique {n r k : ℕ} {x x' z : Word}
    (h : Lifted n r k x z) (h' : Lifted n r k x' z) : x = x' := by
  have e : pad k x = pad k x' := up_unique h h'
  exact (List.cons.inj e).2

theorem lifted_exists {n r k : ℕ} {x : Word} (hx : x.length = n)
    (hw : wt x ≤ k) (hk : k ≤ r) (hr : k+r ≤ n) (hn : 0 < n) :
    ∃ z : Word, Lifted n r k x z ∧ z.length = n ∧ wt z ≤ k+1 ∧
      score z = score x + r ∧ ∃ y ∈ ball x, y ∈ ball z := by
  have hp := pad_limit hw
  have hl : (pad k x).length = n+1 := by simp [pad,hx]
  obtain ⟨u,hu,huL,huW,huS,y,hy,hy'⟩ := up_exists (r:=r+1) hl (by omega) (by omega)
  cases u with
  | nil => simp at huL
  | cons b z =>
    have hr' : pad (k+1) z = b::z := pad_recovers (by rw [huW]; have := pad_parity k x; omega)
    have hl' : z.length = n := Nat.succ.inj huL
    refine ⟨z,?_,hl',?_,?_,y.tail,drop_common (b:=decide (wt x % 2 ≠ k % 2))
      (by intro h; simp [h] at hx; omega) hy,
      drop_common (by intro h; simp [h] at hl'; omega) hy'⟩
    · unfold Lifted
      rwa [hr']
    · rw [wt] at huW; omega
    · have he : score (pad k x) = score x + wt (pad k x) := rfl
      rw [score,he,huW] at huS
      omega

theorem lift_charge {n a r k : ℕ} {C S : Finset Word}
    (hL : C ⊆ words Bool n) (hc : Correct C) (hs : S ⊆ C \ bin n a)
    (hk : k ≤ r) (hr : k+r ≤ n) (hn : 0 < n)
    (h : ∀ x ∈ S, wt x ≤ k ∧ score x + r ≡ a [MOD n+1]) :
    S.card ≤ ((bin n a \ C).filter fun z => wt z ≤ k+1).card := by
  have hC (x) (hx : x ∈ S) := (mem_sdiff.mp (hs hx)).1
  have he (x) (hx : x ∈ S) :=
    lifted_exists (mem_words.mp (hL (hC x hx))) (h x hx).1 hk hr hn
  choose f hdata using he
  apply card_le_card_of_injOn (fun x => if hx : x ∈ S then f x hx else x)
  · intro x hx
    change x ∈ S at hx
    simp only [dif_pos hx]
    obtain ⟨_,hl,hw,he',y,hy,hy'⟩ := hdata x hx
    have ht : f x hx ∈ bin n a :=
      mem_filter.mpr ⟨mem_words.mpr hl,by rw [he']; exact (h x hx).2⟩
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,?_⟩,hw⟩
    intro hz
    have e := hc x (hC x hx) _ hz y hy hy'
    exact (mem_sdiff.mp (hs hx)).2 (e.symm ▸ ht : x ∈ bin n a)
  · intro x hx y hy hxy
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [dif_pos hx,dif_pos hy] at hxy
    have h₁ := (hdata x hx).1
    rw [hxy] at h₁
    exact lifted_unique h₁ (hdata y hy).1

end VT.Wide
#print axioms VT.Wide.lift_charge
