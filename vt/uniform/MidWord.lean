import WideBoundary

/-! Binary words represented by individually labelled ones in zero gaps. -/

namespace VT.Mid

open VT.Wide Finset Del

variable {k z : ℕ}

def counts (x : Fin k → Fin (z+1)) (i : ℕ) : ℕ :=
  (univ.filter fun j => (x j).val = i).card

theorem counts_sum (x : Fin k → Fin (z+1)) :
    (∑ i ∈ range (z+1), counts x i) = k := by
  simp only [counts, card_filter]
  rw [sum_comm]
  simp [sum_ite_eq, (x _).isLt]

private theorem ones (a : ℕ) (w : Word) :
    wt (List.replicate a true ++ w) = wt w + a ∧
    (∀ i, run true (List.replicate a true ++ w) i =
      run true w i + if i = 0 then a else 0) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    refine ⟨?_, ?_⟩
    · simp [wt,ih.1,Nat.add_assoc]
    · intro i
      cases i <;> simp [run,ih.2,Nat.add_assoc]

private theorem realize (z : ℕ) (c : ℕ → ℕ) (hc : ∀ i > z, c i = 0) :
    ∃ w : Word, w.length = wt w + z ∧ wt w = ∑ i ∈ range (z+1), c i ∧
      run true w = c := by
  induction z generalizing c with
  | zero =>
    refine ⟨List.replicate (c 0) true ++ [], ?_, ?_, ?_⟩
    · rw [(ones _ _).1]
      simp [wt]
    · rw [(ones _ _).1]
      simp [wt]
    · funext i
      rw [(ones _ _).2]
      cases i with
      | zero => simp [run]
      | succ i => simp [run,hc _ (Nat.succ_pos i)]
  | succ z ih =>
    obtain ⟨w, hl, hw, he⟩ := ih (fun i => c (i+1)) (fun i hi => hc _ (by omega))
    refine ⟨List.replicate (c 0) true ++ (false::w), ?_, ?_, ?_⟩
    · rw [(ones _ _).1]
      simp [wt]
      omega
    · rw [(ones _ _).1, sum_range_succ']
      simp [wt,hw]
    · funext i
      rw [(ones _ _).2]
      cases i <;> simp [run,he]

private theorem read_exists (x : Fin k → Fin (z+1)) :
    ∃ w : Word, w.length = k+z ∧ wt w = k ∧ run true w = counts x := by
  obtain ⟨w,hl,hw,he⟩ := realize z (counts x) (by
    intro i hi
    simp only [counts,card_filter]
    apply sum_eq_zero
    intro j _
    exact if_neg (by have := (x j).isLt; omega))
  rw [counts_sum] at hw
  exact ⟨w, by omega, hw, he⟩

noncomputable def read (x : Fin k → Fin (z+1)) : Word :=
  Classical.choose (read_exists x)

theorem read_spec (x : Fin k → Fin (z+1)) :
    (read x).length = k+z ∧ wt (read x) = k ∧ run true (read x) = counts x :=
  Classical.choose_spec (read_exists x)

private theorem label {w : Word} (hl : w.length = k+z) (hw : wt w = k) :
    ∃ x : Fin k → Fin (z+1), counts x = run true w := by
  induction w generalizing k z with
  | nil =>
    simp [wt] at hw
    subst k
    exact ⟨Fin.elim0, by funext i; simp [counts,run]⟩
  | cons b w ih =>
    rw [List.length_cons] at hl
    cases b with
    | false =>
      simp [wt] at hw
      cases z with
      | zero => have := wt_le w; omega
      | succ z =>
        obtain ⟨x,hx⟩ := ih (k:=k) (z:=z) (by omega) hw
        refine ⟨fun i => (x i).succ, ?_⟩
        funext i
        cases i with
        | zero => simp [counts,run]
        | succ i =>
          rw [run,← hx]
          simp [counts]
    | true =>
      cases k with
      | zero => simp [wt] at hw
      | succ k =>
        simp [wt] at hw
        obtain ⟨x,hx⟩ := ih (k:=k) (z:=z) (by omega) hw
        refine ⟨Fin.cons (α:=fun _ => Fin (z+1)) 0 x, ?_⟩
        funext i
        cases i with
        | zero =>
          rw [run,← hx]
          simp [counts,card_filter,-sum_boole,Fin.sum_univ_succ, Nat.add_comm]
        | succ i =>
          rw [run,← hx]
          simp [counts,card_filter,-sum_boole,Fin.sum_univ_succ]

theorem read_surj {w : Word} (hl : w.length = k+z) (hw : wt w = k) :
    ∃ x : Fin k → Fin (z+1), read x = w := by
  obtain ⟨x,hx⟩ := label hl hw
  obtain ⟨hl',_,he⟩ := read_spec x
  exact ⟨x, run_inj true (hl'.trans hl.symm) (congrFun (he.trans hx))⟩

end VT.Mid
#print axioms VT.Mid.read_spec
#print axioms VT.Mid.read_surj
