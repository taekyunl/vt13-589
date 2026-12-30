import VTBridge

/-! Conflicts preserved by relabelling consecutive sites at distance at most two. -/

namespace VT.Cross
open Finset

variable {n : ℕ}

/-- A single changed coordinate can be deleted on both sides. -/
theorem flip_conflict (x y : Fin n → Bool) (i : Fin n)
    (hrest : ∀ k, k ≠ i → y k = x k) :
    ∃ a b : Fin n, (List.ofFn x).eraseIdx a.val = (List.ofFn y).eraseIdx b.val := by
  refine ⟨i, i, List.ext_getElem (by simp [List.length_eraseIdx]) ?_⟩
  intro k hk hl
  by_cases h : k < i.val
  · rw [List.getElem_eraseIdx_of_lt hk h, List.getElem_eraseIdx_of_lt hl h,
      List.getElem_ofFn, List.getElem_ofFn]
    exact (hrest _ (by simp only [ne_eq, Fin.ext_iff]; omega)).symm
  · rw [List.getElem_eraseIdx_of_ge hk (not_lt.mp h),
      List.getElem_eraseIdx_of_ge hl (not_lt.mp h), List.getElem_ofFn, List.getElem_ofFn]
    exact (hrest _ (by simp only [ne_eq, Fin.ext_iff]; omega)).symm

/-- A swap across a run of equal bits gives a common deletion. -/
private theorem erase_across (x y : Fin n → Bool) (i j : Fin n)
    (hlt : i < j) (hi : y i = x j)
    (hrest : ∀ k, k ≠ i → k ≠ j → y k = x k)
    (hm : ∀ k, i < k → k < j → x k = x j) :
    (List.ofFn x).eraseIdx i.val = (List.ofFn y).eraseIdx j.val := by
  refine List.ext_getElem (by simp [List.length_eraseIdx, i.isLt, j.isLt]) ?_
  intro k hk hl
  by_cases h : k < i.val
  · rw [List.getElem_eraseIdx_of_lt hk h, List.getElem_eraseIdx_of_lt hl (by omega),
      List.getElem_ofFn, List.getElem_ofFn]
    exact (hrest _ (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)).symm
  by_cases h' : k < j.val
  · rw [List.getElem_eraseIdx_of_ge hk (by omega), List.getElem_eraseIdx_of_lt hl h',
      List.getElem_ofFn, List.getElem_ofFn]
    have hx : ∀ t : Fin n, i < t → t ≤ j → x t = x j := by
      intro t ht ht'
      rcases ht'.eq_or_lt with rfl | hlt'
      · rfl
      exact hm t ht hlt'
    have hy : ∀ t : Fin n, i ≤ t → t < j → y t = x j := by
      intro t ht ht'
      rcases ht.eq_or_lt with rfl | hlt'
      · exact hi
      exact (hrest t (by omega) (by omega)).trans (hm t hlt' ht')
    refine (hx _ ?_ ?_).trans (hy _ ?_ ?_).symm <;> simp only [Fin.lt_def, Fin.le_def] <;> omega
  · rw [List.getElem_eraseIdx_of_ge hk (by omega), List.getElem_eraseIdx_of_ge hl (by omega),
      List.getElem_ofFn, List.getElem_ofFn]
    exact (hrest _ (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)).symm

private theorem forward_swap (x y : Fin n → Bool) (i j : Fin n)
    (hlt : i < j) (hd : j.val ≤ i.val + 2) (hdiff : x i ≠ x j)
    (hi : y i = x j) (hj : y j = x i) (hrest : ∀ k, k ≠ i → k ≠ j → y k = x k) :
    ∃ a b : Fin n, (List.ofFn x).eraseIdx a.val = (List.ofFn y).eraseIdx b.val := by
  by_cases hm : ∀ k, i < k → k < j → x k = x j
  · exact ⟨i, j, erase_across x y i j hlt hi hrest hm⟩
  push Not at hm
  obtain ⟨k,hik,hkj,hk⟩ := hm
  refine ⟨j, i, (erase_across y x i j hlt hj.symm (fun t a b => (hrest t a b).symm) ?_).symm⟩
  intro t ht ht'
  have he : t = k := by omega
  rw [he, hrest k (by omega) (by omega), hj]
  cases h1 : x i <;> cases h2 : x j <;> cases h3 : x k <;> simp_all

/-- At most one bit lies between the swapped sites. It must agree with an endpoint. -/
theorem swap_conflict (x y : Fin n → Bool) (i j : Fin n)
    (hd : Nat.dist i.val j.val ≤ 2) (hdiff : x i ≠ x j)
    (hi : y i = x j) (hj : y j = x i) (hrest : ∀ k, k ≠ i → k ≠ j → y k = x k) :
    ∃ a b : Fin n, (List.ofFn x).eraseIdx a.val = (List.ofFn y).eraseIdx b.val := by
  unfold Nat.dist at hd
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact forward_swap x y i j hlt (by omega) hdiff hi hj hrest
  · exact (hdiff rfl).elim
  exact forward_swap x y j i hgt (by omega) hdiff.symm hj hi (fun k a b => hrest k b a)

#print axioms flip_conflict
#print axioms swap_conflict

end VT.Cross
