import WideRunDef

/-! The run counts determine a word of fixed length. -/
namespace VT.Wide
open Del Finset

theorem run_inj (b : Bool) {x y : Word} (hl : x.length = y.length)
    (h : ∀ i, run b x i = run b y i) : x = y := by
  induction x generalizing y with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons c x ih =>
    cases y with
    | nil => simp at hl
    | cons d y =>
      have h0 := h 0
      have he : c=d := by
        cases b <;> cases c <;> cases d <;> simp [run] at h0 ⊢
      subst d
      have hxy : x.length = y.length := by simpa using hl
      congr 1
      refine ih hxy ?_
      intro i
      by_cases hc : c=b
      · cases i with
        | zero => simpa [run,hc] using h0
        | succ i => simpa [run,hc] using h (i+1)
      · simpa [run,hc] using h (i+1)

theorem run_false_pos {x : Word} {i : ℕ} (h : 0 < run false x i) : i ≤ wt x := by
  induction x generalizing i with
  | nil => simp [run] at h
  | cons b x ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases b with
      | false =>
        simp only [run, if_true] at h
        simpa [wt] using ih h
      | true =>
        simp [run] at h
        simpa [wt] using Nat.succ_le_succ (ih h)

theorem run_eq_zero (b : Bool) (x : Word) (i : ℕ) (h : x.length < i) :
    run b x i = 0 := by
  induction x generalizing i with
  | nil => simp [run]
  | cons c x ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [List.length_cons] at h
      rw [run,ih (i+1) (by omega),ih i (by omega)]
      simp

theorem run_sum_count (b : Bool) (x : Word) (m : ℕ) (hm : x.length < m) :
    (∑ i ∈ range m, run b x i) = x.count b := by
  induction x generalizing m with
  | nil => simp [run]
  | cons c x ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hx : x.length < m := by simpa using hm
      rw [sum_range_succ']
      by_cases hc : c=b
      · subst c
        simp only [run,if_true]
        rw [← add_assoc,← sum_range_succ',ih _ (by omega)]
        simp
      · simp [run,hc,ih m hx]

theorem run_false_sum (x : Word) (m : ℕ) (hm : x.length < m) :
    (∑ i ∈ range m, run false x i) = x.length - wt x := by
  rw [run_sum_count _ _ _ hm]
  clear hm
  induction x with
  | nil => simp [wt]
  | cons b x ih =>
    have hw := wt_le x
    cases b <;> simp [wt,ih]
    omega

theorem run_true_sum (x : Word) (m : ℕ) (hm : x.length < m) :
    (∑ i ∈ range m, run true x i) = wt x := by
  rw [run_sum_count _ _ _ hm]
  clear hm
  induction x with
  | nil => simp [wt]
  | cons b x ih => cases b <;> simp [wt,ih]

#print axioms run_inj
#print axioms run_false_pos
#print axioms run_eq_zero
#print axioms run_false_sum
#print axioms run_true_sum
end VT.Wide
