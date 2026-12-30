import WideRunDef

/-! At a chosen slot insert a one into the reversed prefix and erase
a zero from the suffix. The two score changes have a constant difference. -/
namespace VT.Wide
open Del Finset

private def grow : Word → ℕ → Word
  | x, 0 => true :: x
  | [], _+1 => []
  | true :: x, i+1 => true :: grow x (i+1)
  | false :: x, i+1 => false :: grow x i

private def shrink : Word → ℕ → Word
  | [], _ => []
  | false :: x, 0 => x
  | false :: x, i+1 => false :: shrink x (i+1)
  | true :: x, 0 => true :: x
  | true :: x, i+1 => true :: shrink x i

def transfer (L R : VT.Word) (i : ℕ) : VT.Word × VT.Word :=
  (grow L i, shrink R i)

private theorem grow_split (L : Word) (i : ℕ) (hl : i ≤ L.length - wt L) :
    ∃ a b : Word, L = a ++ b ∧ grow L i = a ++ true :: b ∧ a.length = wt a + i := by
  induction L generalizing i with
  | nil =>
    have e : i = 0 := by simp [wt] at hl; omega
    exact ⟨[], [], rfl, by simp [e,grow], by simp [wt,e]⟩
  | cons c L ih =>
    cases i with
    | zero => exact ⟨[], c :: L, rfl, by simp [grow], by simp [wt]⟩
    | succ i =>
      cases c with
      | false =>
        simp [wt] at hl
        obtain ⟨a,b,h₁,h₂,h₃⟩ := ih i (by omega)
        exact ⟨false :: a,b, by simp [h₁],by rw [grow,h₂]; rfl,by simp [wt,h₃,Nat.add_assoc]⟩
      | true =>
        simp [wt] at hl
        obtain ⟨a,b,h₁,h₂,h₃⟩ := ih (i+1) (by omega)
        exact ⟨true :: a,b, by simp [h₁],by rw [grow,h₂]; rfl,by simp [wt,h₃]; omega⟩

private theorem shrink_split (R : Word) (i : ℕ) (hr : 0 < run false R i) :
    ∃ p q : Word, R = p ++ false :: q ∧ shrink R i = p ++ q ∧ wt p = i := by
  induction R generalizing i with
  | nil => simp [run] at hr
  | cons c R ih =>
    cases i with
    | zero =>
      cases c with
      | false => exact ⟨[],R,rfl,by simp [shrink],by simp [wt]⟩
      | true => simp [run] at hr
    | succ i =>
      cases c with
      | false =>
        simp [run] at hr
        obtain ⟨p,q,h₁,h₂,h₃⟩ := ih (i+1) hr
        exact ⟨false :: p,q, by simp [h₁],by rw [shrink,h₂]; rfl, by simp [wt,h₃]⟩
      | true =>
        simp [run] at hr
        obtain ⟨p,q,h₁,h₂,h₃⟩ := ih i hr
        exact ⟨true :: p,q, by simp [h₁],by rw [shrink,h₂]; rfl, by simp [wt,h₃]⟩

private theorem join_wt (x z : Word) : wt (x ++ z) = wt x + wt z := by
  induction x with
  | nil => simp [wt]
  | cons b x ih => simp only [List.cons_append,wt,ih]; omega

private theorem rev_wt (x : Word) : wt x.reverse = wt x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [join_wt,ih,wt]

private theorem join_score (x z : Word) :
    score (x ++ z) = score x + score z + x.length * wt z := by
  induction x with
  | nil => simp [score]
  | cons b x ih =>
    simp only [List.cons_append,score,wt,join_wt,ih,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem transfer_spec (L R : VT.Word) (i : ℕ) (hl : i ≤ L.length - wt L)
    (hr : 0 < run false R i) :
    let z := transfer L R i
    z.1.length = L.length+1 ∧ z.2.length+1 = R.length ∧
    wt z.1 = wt L+1 ∧ wt z.2 = wt R ∧
    score (z.1.reverse ++ z.2) = score (L.reverse ++ R) + (L.length+1) ∧
    ∃ y ∈ ball (L.reverse ++ R), y ∈ ball (z.1.reverse ++ z.2) := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := grow_split L i hl
  obtain ⟨p,q,h₄,h₅,h₆⟩ := shrink_split R i hr
  dsimp only [transfer]
  rw [h₂,h₅,h₁,h₄]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [Nat.add_assoc]
  · simp [Nat.add_assoc]
  · simp [join_wt,wt,Nat.add_assoc]
  · simp [join_wt,wt]
  · simp only [List.reverse_append,List.reverse_cons,List.length_reverse,List.length_append,
      List.length_cons,List.length_nil,join_score,join_wt,rev_wt,score,wt,Bool.toNat_true,
      Bool.toNat_false,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_zero,Nat.zero_mul]
    omega
  · refine ⟨(a ++ b).reverse ++ (p ++ q),?_,?_⟩
    · exact mem_ball.mpr ⟨(a ++ b).reverse ++ p,q,false,by simp,by simp⟩
    · exact mem_ball.mpr ⟨b.reverse,a.reverse ++ (p ++ q),true,by simp,by simp⟩

private theorem grow_runs (L : Word) (i : ℕ) (hl : i ≤ L.length - wt L) (j : ℕ) :
    run true (grow L i) j = run true L j + (if i = j then 1 else 0) := by
  induction L generalizing i j with
  | nil =>
    have e : i = 0 := by simp [wt] at hl; omega
    cases j <;> simp [e,grow,run]
  | cons c L ih =>
    cases i with
    | zero => cases j <;> simp [grow,run]
    | succ i =>
      cases c with
      | false =>
        simp [wt] at hl
        cases j with
        | zero => simp [grow,run]
        | succ j => simpa [grow,run] using ih i (by omega) j
      | true =>
        simp [wt] at hl
        cases j with
        | zero => simp [grow,run,ih (i+1) (by omega) 0]
        | succ j => simpa [grow,run] using ih (i+1) (by omega) (j+1)

private theorem shrink_runs (R : Word) (i : ℕ) (hr : 0 < run false R i) (j : ℕ) :
    run false R j = run false (shrink R i) j + (if i = j then 1 else 0) := by
  induction R generalizing i j with
  | nil => simp [run] at hr
  | cons c R ih =>
    cases i with
    | zero =>
      cases c with
      | false => cases j <;> simp [run,shrink]
      | true => simp [run] at hr
    | succ i =>
      cases c with
      | false =>
        simp [run] at hr
        cases j with
        | zero => simp [run,shrink,ih (i+1) hr 0]
        | succ j => simpa [run,shrink] using ih (i+1) hr (j+1)
      | true =>
        simp [run] at hr
        cases j with
        | zero => simp [run,shrink]
        | succ j => simpa [run,shrink] using ih i hr j

theorem transfer_runs (L R : VT.Word) (i : ℕ) (hl : i ≤ L.length - wt L)
    (hr : 0 < run false R i) (j : ℕ) :
    let z := transfer L R i
    run true z.1 j = run true L j + (if i = j then 1 else 0) ∧
    run false R j = run false z.2 j + (if i = j then 1 else 0) :=
  ⟨grow_runs L i hl j,shrink_runs R i hr j⟩

end VT.Wide
#print axioms VT.Wide.transfer_spec
#print axioms VT.Wide.transfer_runs
