import LightData

/-! Collision tests on numerical labels, using the distinct output labels as bit positions. -/
namespace VT.Axis
open Del

def drop (a i : ℕ) := a % 2^i + 2^i * (a / 2^(i+1))

theorem drop_cons (b : Bool) (x : Word) (i : ℕ) :
    drop (bits (b::x)) (i+1) = b.toNat + 2 * drop (bits x) i := by
  let a := bits (b::x)
  have h : a / 2 = bits x := by
    unfold a
    cases b <;> simp [bits]; omega
  have r : a % 2 = b.toNat := by
    unfold a
    cases b <;> simp [bits]
  have s := Nat.mod_add_div (a % (2 * 2^i)) 2
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, h, r] at s
  have t : a / 2^(i+1+1) = bits x / 2^(i+1) := by
    rw [pow_succ' 2 (i+1),← Nat.div_div_eq_div_mul,h]
  change drop a _ = _
  unfold drop
  rw [t, pow_succ' 2 i, ← s]
  ring

theorem realizes {x : Word} {i : ℕ} (hi : i < x.length) :
    ∃ y ∈ ball x, bits y = drop (bits x) i := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b x ih =>
    cases i with
    | zero =>
      refine ⟨x,mem_ball.mpr ⟨[],x,b,rfl,rfl⟩,?_⟩
      cases b <;> simp [bits,drop] <;> omega
    | succ i =>
      obtain ⟨y,hy,e⟩ := ih (Nat.lt_of_succ_lt_succ hi)
      refine ⟨b::y,?_,?_⟩
      · obtain ⟨u,v,c,rfl,rfl⟩ := mem_ball.mp hy
        exact mem_ball.mpr ⟨b::u,v,c,rfl,rfl⟩
      · rw [drop_cons, bits, e]

def outputs (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 ^ drop a k ||| outputs a k

theorem output_bit {a k j : ℕ} (h : (outputs a k).testBit j = true) :
    ∃ i < k, drop a i = j := by
  induction k with
  | zero => simp [outputs] at h
  | succ k ih =>
    rw [outputs,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h
    · exact ⟨k,Nat.lt_succ_self _,h⟩
    obtain ⟨i,hi,e⟩ := ih h
    exact ⟨i,Nat.lt_succ_of_lt hi,e⟩

def collision (a b : ℕ) : Bool := (outputs a 13 &&& outputs b 13) != 0

theorem collides {x z : Word} (hx : x.length = 13) (hz : z.length = 13)
    (h : collision (bits x) (bits z) = true) : ∃ y, y ∈ Del.ball x ∧ y ∈ Del.ball z := by
  have hn : outputs (bits x) 13 &&& outputs (bits z) 13 ≠ 0 := by simpa [collision] using h
  have hex : ∃ j, (outputs (bits x) 13 &&& outputs (bits z) 13).testBit j = true := by
    by_contra! no
    apply hn
    apply Nat.eq_of_testBit_eq
    intro j
    simpa using no j
  obtain ⟨j,hj⟩ := hex
  rw [Nat.testBit_and,Bool.and_eq_true] at hj
  obtain ⟨i,hi,ei⟩ := output_bit hj.1
  obtain ⟨l,hl,el⟩ := output_bit hj.2
  obtain ⟨p,hp,ep⟩ := realizes (x:=x) (i:=i) (by omega)
  obtain ⟨q,hq,eq⟩ := realizes (x:=z) (i:=l) (by omega)
  have h1 := length_ball hp
  have h2 := length_ball hq
  have he : p = q := Residual.label_unique (by omega) (by rw [ep,eq,ei,el])
  exact ⟨p,hp,he.symm ▸ hq⟩

end VT.Axis
#print axioms VT.Axis.collides
