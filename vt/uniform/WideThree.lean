import WideStack

/-! Three consecutive grades, and the exact additional hypotheses for
    transporting any larger number by the same operator. -/
namespace VT.Wide
open Finset VT.Cross VT.Sloane Del
variable {n : ℕ}

def row (n a : ℕ) := univ.filter fun x : Vec n => sc x % (n+1) = a % (n+1)

theorem row_size (hk : ∃ r : ℕ, n+1 = 2^r) (a : ℕ) :
    (row n a).card = (vtZero n).card := by
  have h : asWords (row n a) = bin n (a%(n+1)) := by
    ext z
    simp only [asWords,mem_image,row,mem_filter,mem_univ,true_and,bin,
      Nat.mod_mod,sc]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨by simp,hx⟩
    · rintro ⟨hz,he⟩
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact ⟨x,he,rfl⟩
  rw [← card_asWords,h]
  exact bin_card hk (Nat.mod_lt _ (by omega))

def line (C : Finset (Vec n)) (a : ℕ) (f : C → ZMod 2) (i : ℕ) : Amp n :=
  fun x => if h : x ∈ C then
    if sc x % (n+1) = (a+i) % (n+1) then f ⟨x,h⟩ else 0
  else 0

theorem line_inside (C : Finset (Vec n)) (a : ℕ) (f : C → ZMod 2) (i : ℕ) :
    Inside C (line C a f i) := by
  intro x hx
  by_contra h
  simp [line,h] at hx

theorem line_grade (C : Finset (Vec n)) (a : ℕ) (f : C → ZMod 2) (i : ℕ) :
    AtGrade (a+i) (line C a f i) := by
  intro x hx
  unfold Nat.ModEq
  by_contra h
  simp [line,h] at hx

def Window (C : Finset (Vec n)) (a k : ℕ) :=
  ∀ x ∈ C, ∃ i ≤ k, sc x ≡ a+i [MOD n+1]

theorem transport_bound {C : Finset (Vec n)} {a k : ℕ}
    (hk : ∃ r : ℕ, n+1 = 2^r) (hn : 0 < n) (hw : Window C a k)
    (hv : ∀ d, 0 < d → d ≤ k → Vanish C d) : C.card ≤ (vtZero n).card := by
  let enc : (C → ZMod 2) → (row n a → ZMod 2) :=
    fun f x => pack (line C a f) k x.val
  have inj : Function.Injective enc := by
    intro f g he
    have hP : pack (line C a f) k = pack (line C a g) k := by
      funext x
      by_cases hx : x ∈ row n a
      · exact congrFun he ⟨x,hx⟩
      have hz (t : C → ZMod 2) : pack (line C a t) k x = 0 := by
        by_contra h
        exact hx (mem_filter.mpr ⟨mem_univ _,pack_grade hn a k (line C a t)
          (fun i _ => line_grade _ _ _ _) x h⟩)
      rw [hz,hz]
    have heq := unpack hk k hv (line C a f) (line C a g)
      (fun i _ => line_inside _ _ _ _) (fun i _ => line_inside _ _ _ _) hP
    funext x
    obtain ⟨i,hi,hs⟩ := hw x.val x.property
    unfold Nat.ModEq at hs
    simpa [line, x.property, hs] using congrFun (heq i hi) x.val
  have h := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_fun,ZMod.card,Fintype.card_coe,row_size hk] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem dyadic_window {C : Finset (Vec n)} {a k : ℕ}
    (hk : ∃ r : ℕ, n+1 = 2^r) (hn : 0 < n) (hl : k ≤ n)
    (hc : CorrectsSingleDeletion C) (hw : Window C a k)
    (hv : ∀ d, 3 ≤ d → d ≤ k → Vanish C d) : C.card ≤ (vtZero n).card := by
  refine transport_bound hk hn hw ?_
  intro d hd h
  by_cases he : d ≤ 2
  · exact short_vanish hc hd he (by omega)
  exact hv d (by omega) h

theorem dyadic_three {C : Finset (Vec n)} (hk : ∃ r : ℕ, n+1 = 2^r)
    (hn : 2 ≤ n) (hc : CorrectsSingleDeletion C) (a : ℕ)
    (hs : ∀ x ∈ C, sc x ≡ a [MOD n+1] ∨ sc x ≡ a+1 [MOD n+1] ∨
        sc x ≡ a+2 [MOD n+1]) : C.card ≤ (vtZero n).card := by
  refine dyadic_window (a:=a) hk (by omega) hn hc ?_ (by intro d h h'; omega)
  intro x hx
  rcases hs x hx with h|h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩

end VT.Wide
#print axioms VT.Wide.dyadic_window
#print axioms VT.Wide.dyadic_three
