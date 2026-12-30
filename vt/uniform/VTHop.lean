import VTBridge

namespace VT.Cyclic
open Finset Del

def proj {n : ℕ} (s : Finset (Fin (n+1))) : Word :=
  List.ofFn fun i : Fin n => decide (i.succ ∈ s)

variable {n : ℕ}

theorem score_proj (s : Finset (Fin (n+1))) : score (proj s) = ∑ j ∈ s, j.val := by
  have he : s = (univ : Finset (Fin (n+1))).filter (· ∈ s) := by ext; simp
  conv_rhs => rw [he, sum_filter, Fin.sum_univ_succ]
  simp [proj, Sloane.score_ofFn]

private theorem conflict (hn : 0 < n) (s : Finset (Fin (n+1))) (i : Fin (n+1))
    (ha : i+1 ∉ s) :
    ∃ y ∈ ball (proj s), y ∈ ball (proj (insert (i+1) (s.erase i))) := by
  let l := i.val - 1
  let r := min i.val (n-1)
  have hl : l < n := by unfold l; omega
  have hr : r < n := by unfold r; omega
  have hstep : (i+1).val = if i.val = n then 0 else i.val + 1 := by
    simp only [Fin.val_add_one, Fin.ext_iff, Fin.val_last]
  refine ⟨(proj s).eraseIdx l, Sloane.ball_ofFn_iff.mpr ⟨⟨l,hl⟩,rfl⟩,
    Sloane.ball_ofFn_iff.mpr ⟨⟨r,hr⟩,?_⟩⟩
  change (proj (insert (i+1) (s.erase i))).eraseIdx r = (proj s).eraseIdx l
  apply List.ext_getElem
  · simp [proj,List.length_eraseIdx,hl,hr]
  intro j h₁ h₂
  have hj : j < n-1 := by simpa [proj,List.length_eraseIdx,hl] using h₂
  unfold proj at h₁ h₂ ⊢
  rw [List.getElem_eraseIdx h₁,List.getElem_eraseIdx h₂]
  split_ifs <;> simp only [List.getElem_ofFn, decide_eq_decide, mem_insert, mem_erase]
  · simp only [Ne, Fin.ext_iff, Fin.val_succ]
    have h1 : j+1 ≠ i.val := by omega
    have h2 : j+1 ≠ (i+1).val := by split at hstep <;> omega
    simp [h1,h2]
  · have e₁ (h : j < n) : (⟨j,h⟩ : Fin n).succ = i := by
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    have e₂ (h : j+1 < n) : (⟨j+1,h⟩ : Fin n).succ = i+1 := by
      apply Fin.ext
      simp only [Fin.val_succ]
      split at hstep <;> omega
    have hn' : i ≠ i+1 := by simp only [Ne,Fin.ext_iff]; split at hstep <;> omega
    simp only [e₁,e₂,hn',ha,ne_eq,not_true_eq_false, false_and, or_self]
  · omega
  · simp only [Ne, Fin.ext_iff, Fin.val_succ]
    have h1 : j+1+1 ≠ i.val := by omega
    have h2 : j+1+1 ≠ (i+1).val := by split at hstep <;> omega
    simp [h1,h2]

theorem hop (hn : 0 < n) (s : Finset (Fin (n+1))) (i : Fin (n+1))
    (hi : i ∈ s) (ha : i+1 ∉ s) :
    let t := insert (i+1) (s.erase i)
    score (proj t) % (n+1) = (score (proj s) + 1) % (n+1) ∧
      ∃ y ∈ ball (proj s), y ∈ ball (proj t) := by
  refine ⟨?_, conflict hn s i ha⟩
  have h₁ : i+1 ∉ s.erase i := fun h => ha (mem_erase.mp h).2
  have h₂ : (i+1).val = (i.val+1) % (n+1) := by
    cases n with
    | zero => omega
    | succ n => rw [Fin.val_add, Fin.val_one]
  rw [score_proj, score_proj, sum_insert h₁, h₂, Nat.mod_add_mod, add_comm,
    ← add_assoc, sum_erase_add _ _ hi]

end VT.Cyclic
#print axioms VT.Cyclic.hop
