import RigidPairs

/-! Independent verification of finite lists of prescribed codewords.
An out-of-order or repeated label never earns an additional reward. -/
namespace VT.Record13
open Finset Del
set_option maxHeartbeats 4000000

def meets (C : Finset Word) (row : List ℕ) : Prop :=
  ∀ j ∈ row, j ∈ C.image bits

def scan (f : ℕ → ℕ) (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::r => if k ≤ i then f i + scan f (i+1) r else scan f k r

theorem lower (f : ℕ → ℕ) (row : List ℕ) (k : ℕ) (V : Finset ℕ)
    (h : ∀ j ∈ row, k ≤ j → j ∈ V) :
    scan f k row ≤ ∑ i ∈ V, f i := by
  induction row generalizing V k with
  | nil => simp [scan]
  | cons i row ih =>
    rw [scan]
    split
    · rename_i hi
      have w := h i (by simp) hi
      rw [← add_sum_erase V f w]
      refine Nat.add_le_add_left (ih (i+1) (V.erase i) ?_) _
      intro j hj ge
      exact mem_erase.mpr ⟨by omega,h j (List.mem_cons_of_mem _ hj) (by omega)⟩
    · exact ih k V fun j hj ge => h j (List.mem_cons_of_mem _ hj) ge

def check (p : Word → ℕ) (f : ℕ → ℕ) (a : ℕ) (x : Word) :=
  if a + f (bits x) ≤ pay p x then 0 else 1

theorem cost (p : Word → ℕ) (f : ℕ → ℕ) (a B : ℕ)
    (test : cube 13 (check p f a) = 0) (budget : cube 12 p = B)
    {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) :
    C.card*a + (∑ i ∈ C.image bits, f i) ≤ B := by
  rw [cube_eq] at test budget
  have admissible (x : Word) (hx : x ∈ C) :
      a + f (bits x) ≤ pay p x := by
    have v := (single_le_sum (f:=check p f a) (fun _ _ => Nat.zero_le _) (L hx)).trans test.le
    unfold check at v
    split at v <;> omega
  have h := sum_le_sum admissible
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  have hi : Set.InjOn bits (↑C : Set Word) := by
    intro x hx y hy
    exact Residual.label_unique ((mem_words.mp (L hx)).trans (mem_words.mp (L hy)).symm)
  rw [sum_image hi,← budget,← partition_outputs L H]
  simp_rw [← pay_eq]
  exact h.trans (Nat.le_add_right _ _)

def cheap (k : ℕ) (f : ℕ → ℕ) (a B : ℕ) (row : List ℕ) : Bool :=
  decide (B < (k+1)*a + scan f 0 row)

def covers (book : List (List ℕ)) (C : Finset Word) :=
  ∃ r ∈ book, meets C r

theorem close {C : Finset Word} {f : ℕ → ℕ} {a B : ℕ}
    (costed : C.card*a + (∑ i ∈ C.image bits, f i) ≤ B)
    (k : ℕ) (book : List (List ℕ)) (checked : book.all (cheap k f a B) = true)
    (row : covers book C) : C.card ≤ k := by
  obtain ⟨r,h,hit⟩ := row
  have c := List.all_eq_true.mp checked r h
  unfold cheap at c
  have low := of_decide_eq_true c
  have paid := lower f r 0 (C.image bits) (fun i hi _ => hit i hi)
  have b : C.card*a < (k+1)*a := by omega
  have := Nat.lt_of_mul_lt_mul_right b
  omega

theorem append {u v : List (List ℕ)}
    (hu : ∀ C ⊆ words Bool 13, Correct C → covers u C → C.card ≤ 586)
    (hv : ∀ C ⊆ words Bool 13, Correct C → covers v C → C.card ≤ 586) :
    ∀ C ⊆ words Bool 13, Correct C → covers (u++v) C → C.card ≤ 586 := by
  rintro C l h ⟨r,hr,hc⟩
  rcases List.mem_append.mp hr with e|e
  · exact hu C l h ⟨r,e,hc⟩
  · exact hv C l h ⟨r,e,hc⟩

#print axioms cost
#print axioms close
end VT.Record13
