import DelBase

/-! VT parents indexed by the increase in the position sum.
The first position has weight one. -/
namespace VT
open Del Finset
abbrev Word := List Bool

def wt : Word → ℕ
  | [] => 0
  | b::x => wt x + b.toNat

def score : Word → ℕ
  | [] => 0
  | b::x => score x + wt (b::x)

def parent : Word → ℕ → Word
  | [], d => [decide (0 < d)]
  | b::y, d =>
    if d ≤ wt y then b :: parent y d
    else if d = wt y + 1 then (!b) :: b :: y
    else b :: parent y (d-1)

theorem wt_le (y : Word) : wt y ≤ y.length := by
  induction y with
  | nil => simp [wt]
  | cons b y ih => cases b <;> simp [wt] <;> omega

theorem left (b : Bool) (y : Word) : y ∈ ball (b::y) :=
  mem_ball.mpr ⟨[], y, b, rfl, rfl⟩

theorem prepend (b : Bool) {x y : Word} (h : y ∈ ball x) : b::y ∈ ball (b::x) := by
  obtain ⟨u,v,c,rfl,rfl⟩ := mem_ball.mp h
  exact mem_ball.mpr ⟨b::u,v,c,rfl,rfl⟩

theorem parent_spec (y : Word) (d : ℕ) (h : d ≤ y.length+1) :
    y ∈ ball (parent y d) ∧ score (parent y d) = score y + d ∧
    wt (parent y d) = wt y + if d ≤ wt y then 0 else 1 := by
  induction y generalizing d with
  | nil =>
    simp only [List.length_nil] at h
    interval_cases d <;> simp [parent,ball,score,wt]
  | cons b y ih =>
    rw [List.length_cons] at h
    rw [parent]
    split
    · rename_i he
      have hh := ih d (by have := wt_le y; omega)
      refine ⟨prepend _ hh.1, ?_⟩
      rw [score, score, wt, wt, hh.2.1, hh.2.2, if_pos he]
      split <;> omega
    · split
      · refine ⟨left _ _, ?_⟩
        cases b <;> simp only [score, wt, Bool.not_true, Bool.not_false, Bool.toNat_true,
          Bool.toNat_false] <;> split <;> omega
      · have hh := ih (d-1) (by omega)
        refine ⟨prepend _ hh.1, ?_⟩
        rw [score, score, wt, wt, hh.2.1, hh.2.2, if_neg (show ¬ d-1 ≤ wt y by omega)]
        cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> split <;> omega

theorem parent_first (b : Bool) (y : Word) : parent y (wt y + b.toNat) = b::y := by
  induction y with
  | nil => cases b <;> simp [wt,parent]
  | cons c y ih =>
    rw [parent,wt]
    cases b <;> cases c <;> simp [Bool.toNat] at ih ⊢ <;> omega


theorem as_parent {x y : Word} (h : y ∈ ball x) :
    ∃ d ≤ y.length + 1, x = parent y d := by
  obtain ⟨u,v,c,rfl,rfl⟩ := mem_ball.mp h
  clear h
  induction u with
  | nil =>
    simp only [List.nil_append]
    refine ⟨_, ?_, (parent_first c v).symm⟩
    have := wt_le v
    cases c <;> simp <;> omega
  | cons b u ih =>
    obtain ⟨d,hd,he⟩ := ih
    simp only [List.cons_append, List.length_cons, he]
    by_cases hh : d ≤ wt (u ++ v)
    · exact ⟨d, by omega, by rw [parent,if_pos hh]⟩
    · exact ⟨d+1,by omega,by rw [parent,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]⟩

def zero (n : ℕ) := (words Bool n).filter fun x => score x % (n+1) = 0

def Correct (C : Finset Word) : Prop :=
  ∀ x ∈ C, ∀ z ∈ C, ∀ y ∈ ball x, y ∈ ball z → x = z

def Optimal (n : ℕ) : Prop :=
  ∀ C : Finset Word, C ⊆ words Bool n → Correct C → C.card ≤ (zero n).card

@[simp] theorem mem_zero {x : Word} {n : ℕ} :
    x ∈ zero n ↔ x.length = n ∧ score x % (n+1) = 0 := by
  simp [zero]

theorem same_parent {n : ℕ} {x z y : Word}
    (hxy : y ∈ ball x) (hzy : y ∈ ball z) (hx : x.length = n)
    (h : score x % (n+1) = score z % (n+1)) : x = z := by
  have hlen := length_ball hxy
  obtain ⟨i,hi,rfl⟩ := as_parent hxy
  obtain ⟨j,hj,rfl⟩ := as_parent hzy
  have e : i = j := by
    rw [(parent_spec _ i hi).2.1,(parent_spec _ j hj).2.1] at h
    have ha : Nat.ModEq (n+1) i j := Nat.ModEq.add_left_cancel' (score y) h
    exact ha.eq_of_lt_of_lt (by omega) (by omega)
  rw [e]

theorem zero_correct (n : ℕ) : Correct (zero n) := by
  intro x hx z hz y hy hy'
  exact same_parent hy hy' (mem_zero.mp hx).1
    ((mem_zero.mp hx).2.trans (mem_zero.mp hz).2.symm)

end VT
#print axioms VT.zero_correct

