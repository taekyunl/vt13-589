import VTHop

/-! Dropping the zeroth coordinate identifies odd subsets of Fin (n+1)
with arbitrary binary words of length n. -/

namespace VT.Cyclic
open Del Finset

@[simp] theorem proj_length {n : ℕ} (s : Finset (Fin (n+1))) : (proj s).length = n :=
  List.length_ofFn

theorem proj_surj {n : ℕ} (x : Word) (hx : x.length = n) :
    ∃ s : Finset (Fin (n+1)), Odd s.card ∧ proj s = x := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp (show x ∈ words Bool n from mem_words.mpr hx)
  let s := (univ.filter (fun i : Fin n => u i = true)).image Fin.succ
  have hs : (0 : Fin (n+1)) ∉ s := by simp [s]
  have hp : proj s = List.ofFn u := by
    unfold proj
    congr 1
    funext i
    simp [s]
  by_cases h : Odd s.card
  · exact ⟨s,h,hp⟩
  · refine ⟨insert 0 s, ?_, ?_⟩
    · rw [card_insert_of_notMem hs, Nat.odd_iff]
      rw [Nat.odd_iff] at h
      omega
    · rw [← hp]
      simp [proj]

theorem proj_inj {n : ℕ} {s t : Finset (Fin (n+1))}
    (hs : Odd s.card) (ht : Odd t.card) (he : proj s = proj t) : s = t := by
  have hmem (i : Fin n) : i.succ ∈ s ↔ i.succ ∈ t := by
    unfold proj at he
    have := congrFun (List.ofFn_injective he) i
    simpa using this
  have herr : s.erase 0 = t.erase 0 := by
    ext i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp [hmem]
  have hcard := congrArg Finset.card herr
  rw [Nat.odd_iff] at hs ht
  ext i
  refine Fin.cases ?_ hmem i
  by_cases h : (0 : Fin (n+1)) ∈ s <;> by_cases k : (0 : Fin (n+1)) ∈ t
  · exact iff_of_true h k
  · rw [card_erase_of_mem h, erase_eq_of_notMem k] at hcard
    omega
  · rw [erase_eq_of_notMem h, card_erase_of_mem k] at hcard
    omega
  · exact iff_of_false h k

def layer (x : Word) : ℕ := wt x + if Odd (wt x) then 0 else 1

theorem proj_layer {n : ℕ} (s : Finset (Fin (n+1))) (hs : Odd s.card) :
    layer (proj s) = s.card := by
  have h : s.card = (if 0 ∈ s then 1 else 0) + wt (proj s) := by
    have hsum : s.card = ∑ i : Fin (n+1), if i ∈ s then (1:ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [hsum, Fin.sum_univ_succ, proj, Sloane.wt_ofFn]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.succ ∈ s <;> simp [hi]
  unfold layer
  simp only [Nat.odd_iff] at hs ⊢
  split at h <;> split <;> omega

end VT.Cyclic

#print axioms VT.Cyclic.proj_length
#print axioms VT.Cyclic.proj_surj
#print axioms VT.Cyclic.proj_inj
#print axioms VT.Cyclic.proj_layer
