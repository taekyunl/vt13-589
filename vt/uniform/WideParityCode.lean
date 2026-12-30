import WideParityHistory

/-! Parity tests for codes with any number of unused outputs. -/
namespace VT.WideParity
open Del Finset

def invert (x : Word) : Word := x.map Bool.not

@[simp] lemma invert_twice (x : Word) : invert (invert x) = x := by
  simp [invert, List.map_map, Function.comp_def]

lemma invert_ball {x y : Word} (h : y ∈ ball x) : invert y ∈ ball (invert x) := by
  obtain ⟨u,v,b,rfl,rfl⟩ := mem_ball.mp h
  exact mem_ball.mpr ⟨invert u,invert v,!b,by simp [invert],by simp [invert]⟩

lemma invert_histories (t : ℕ) (x : Word) : histories t (invert x) = histories t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [histories,histories]
    symm
    refine sum_bij' (fun y _ => invert y) (fun y _ => invert y) (fun _ h => invert_ball h)
      (fun _ h => ?_) (fun y _ => invert_twice y) (fun y _ => invert_twice y)
      (fun y _ => (ih y).symm)
    simpa using invert_ball h

lemma total_zero (t n : ℕ) (hn : 0 < n) :
    ∑ y ∈ words Bool n, (histories t y : K) = 0 := by
  refine sum_involution (fun y _ => invert y) ?_ ?_ ?_ (fun y _ => invert_twice y)
  · intro y _
    rw [invert_histories]
    exact twoK _
  · intro y hy _
    have hlen := mem_words.mp hy
    cases y with
    | nil => simp at hlen; omega
    | cons b y => cases b <;> simp [invert]
  · intro y hy
    simpa [invert] using mem_words.mp hy

def unused (n : ℕ) (C : Finset Word) := words Bool (n-1) \ C.biUnion ball

variable {n : ℕ} {C : Finset Word}

lemma balance (hn : 2 ≤ n) (hC : C ⊆ words Bool n) (hc : Correct C) (t : ℕ) :
    ∑ x ∈ C, (histories (t+1) x : K) =
      ∑ y ∈ unused n C, (histories t y : K) := by
  have hd : (C : Set Word).PairwiseDisjoint ball := by
    intro x hx z hz hne
    exact disjoint_left.mpr fun y hy hy' => hne (hc x hx z hz y hy hy')
  have hsub : C.biUnion ball ⊆ words Bool (n-1) := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    exact mem_words.mpr (by have := length_ball hy; have := mem_words.mp (hC hx); omega)
  have h := sum_sdiff (f:=fun y => (histories t y : K)) hsub
  rw [sum_biUnion hd,total_zero t _ (by omega)] at h
  simp only [histories,Nat.cast_sum]
  unfold unused
  exact add_left_cancel (h.trans (twoK _).symm)

/-- The parity contribution of the two mirror coordinates equals the parity
of the shorter histories starting at uncovered words, after adding code size. -/
theorem code_parity (hn : 2 ≤ n) (hC : C ⊆ words Bool n) (hc : Correct C)
    (j : ℕ) (hr : 2^j ≤ n) :
    (C.card : K) + ∑ x ∈ C, (bitAt x (2^j-1) + bitAt x (n-2^j)) =
      ∑ y ∈ unused n C, (histories (2^j-1) y : K) := by
  have ht := balance hn hC hc (2^j-1)
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide : 0 < (2:ℕ)))] at ht
  rw [← ht]
  have hsize : (C.card : K) = ∑ _x ∈ C, (1 : K) := by simp
  rw [hsize,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hl := mem_words.mp (hC hx)
  rw [history_parity j x (by omega), hl,add_assoc]

/-- Dyadic specialization. The two mirror positions coincide. -/
theorem dyadic_parity (hn : 2 ≤ n) (hC : C ⊆ words Bool n) (hc : Correct C)
    (j : ℕ) (hd : n+1 = 2^j+2^j) :
    (C.card : K) = ∑ y ∈ unused n C, (histories (2^j-1) y : K) := by
  have h := code_parity hn hC hc j (by omega)
  rw [show n-2^j = 2^j-1 by omega] at h
  simpa only [twoK,sum_const_zero,add_zero] using h

theorem perfect_even (hn : 2 ≤ n) (hC : C ⊆ words Bool n) (hc : Correct C)
    (j : ℕ) (hd : n+1 = 2^j+2^j) (hp : unused n C = ∅) : Even C.card := by
  have h := dyadic_parity hn hC hc j hd
  rw [hp,sum_empty] at h
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff C.card 2).mp h)

theorem odd_needs_hole (hn : 2 ≤ n) (hC : C ⊆ words Bool n) (hc : Correct C)
    (j : ℕ) (hd : n+1 = 2^j+2^j) (ho : Odd C.card) :
    ∃ y ∈ unused n C, Odd (histories (2^j-1) y) := by
  have h := dyadic_parity hn hC hc j hd
  have hnz : (C.card : K) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hh => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hh)
  rw [h] at hnz
  obtain ⟨y,hy,hnz⟩ := exists_ne_zero_of_sum_ne_zero hnz
  refine ⟨y,hy,Nat.not_even_iff_odd.mp ?_⟩
  rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
  exact hnz

#print axioms code_parity
#print axioms dyadic_parity
#print axioms perfect_even
#print axioms odd_needs_hole
end VT.WideParity
