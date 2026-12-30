import CrossHop
import UniformVT

/-! Reorder the coordinates along a path of steps of length one or two.
    A mask may also change the weights. Only the two-site changes at a
    transition of the mask require a check in the original code. -/
namespace VT.Cross
open Finset VT.Cyclic VT.Sloane
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → Bool

def Short (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, (j : Fin n).val = i.val + 1 → Nat.dist (p i).val (p j).val ≤ 2

/-- At a change of the mask exclude a pair differing just at these two sites.
    Unlike an actual swap, 00 versus 11 need not share an erasure. -/
def Seam (C : Finset (Vec n)) (p : Equiv.Perm (Fin n)) (b : Vec n) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ i j : Fin n, j.val = i.val + 1 → b (p i) ≠ b (p j) →
    (∀ k, k ≠ p i → k ≠ p j → y k = x k) → x = y

def encode (p : Equiv.Perm (Fin n)) (b x : Vec n) : VT.Word :=
  List.ofFn fun i => Bool.xor (x (p i)) (b (p i))

theorem encode_inj (p : Equiv.Perm (Fin n)) (b : Vec n) :
    Function.Injective (encode p b) := by
  intro x y he
  have h := List.ofFn_injective he
  funext k
  obtain ⟨i,rfl⟩ := p.surjective k
  have hi := congrFun h i
  cases hb : b (p i) <;> simp [hb] at hi <;> exact hi

def Stable (n : ℕ) (A : Finset VT.Word) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ Pred n x y

theorem stable_image {C : Finset (Vec n)} (hc : CorrectsSingleDeletion C)
    {p : Equiv.Perm (Fin n)} {b : Vec n} (hp : Short p) (hb : Seam C p b) :
    Stable n (C.image (encode p b)) := by
  rintro _ hx' _ hy' ⟨s,_,hs,i,hi,ha,ht⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hx'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hy'
  have hstep : (i+1).val = if i.val = n then 0 else i.val + 1 := by
    simp only [Fin.val_add_one, Fin.ext_iff, Fin.val_last]
  have H (j : Fin n) : decide (j.succ ∈ s) = Bool.xor (x (p j)) (b (p j)) :=
    congrFun (List.ofFn_injective hs) j
  have K (j : Fin n) : decide (j.succ ∈ insert (i+1) (s.erase i)) =
      Bool.xor (y (p j)) (b (p j)) := congrFun (List.ofFn_injective ht) j
  have away (j : Fin n) (h₁ : j.succ ≠ i) (h₂ : j.succ ≠ i+1) : y (p j) = x (p j) := by
    have h := K j
    rw [show decide (j.succ ∈ insert (i+1) (s.erase i)) = decide (j.succ ∈ s)
      by simp [h₁, h₂], H j] at h
    cases he : b (p j) <;> simp [he] at h <;> exact h.symm
  have different : x ≠ y := by
    intro e
    have odd' : Odd (insert (i+1) (s.erase i)).card := by
      rw [card_insert_of_notMem (fun h => ha (mem_erase.mp h).2), card_erase_of_mem hi,
        Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩)]
      assumption
    have eq := proj_inj (by assumption) odd' (hs.trans ((congrArg (encode p b) e).trans ht.symm))
    exact ha (eq.symm ▸ mem_insert_self _ _)
  have impossible (h : ∃ a d : Fin n, (List.ofFn x).eraseIdx a.val =
      (List.ofFn y).eraseIdx d.val) : False := by
    obtain ⟨a,d,he⟩ := h
    exact different (hc _ hx _ hy a d he)
  have hn : 0 < n := by
    by_contra! hn
    exact different (by funext k; have := k.isLt; omega)
  by_cases h0 : i.val = 0
  · let j : Fin n := ⟨0, hn⟩
    apply impossible (flip_conflict x y (p j) ?_)
    intro k hk
    obtain ⟨l,rfl⟩ := p.surjective k
    have h := mt (congrArg p) hk
    simp only [j,Fin.ext_iff] at h
    apply away <;> simp only [Ne,Fin.ext_iff,Fin.val_succ] <;> split at hstep <;> omega
  by_cases hn' : i.val = n
  · let j : Fin n := ⟨n-1, by omega⟩
    apply impossible (flip_conflict x y (p j) ?_)
    intro k hk
    obtain ⟨l,rfl⟩ := p.surjective k
    have h := mt (congrArg p) hk
    simp only [j,Fin.ext_iff] at h
    apply away <;> simp only [Ne,Fin.ext_iff,Fin.val_succ] <;> split at hstep <;> omega
  let j : Fin n := ⟨i.val-1, by omega⟩
  let l : Fin n := ⟨i.val, by omega⟩
  have hj : j.succ = i := by ext; simp [j]; omega
  have hl : l.succ = i+1 := by ext; simp [l,hstep,hn']
  have hstep' : l.val = j.val+1 := by simp [j,l]; omega
  have hr : ∀ k, k ≠ p j → k ≠ p l → y k = x k := by
    intro k h₁ h₂
    obtain ⟨t,rfl⟩ := p.surjective k
    apply away
    · rw [← hj]; exact fun he => h₁ (congrArg p (Fin.succ_injective _ he))
    · rw [← hl]; exact fun he => h₂ (congrArg p (Fin.succ_injective _ he))
  by_cases h : b (p j) = b (p l)
  · have h₁ := H j
    have h₂ := H l
    have h₃ := K j
    have h₄ := K l
    have hne : i ≠ i+1 := fun e => ha (e ▸ hi)
    simp only [hj,hl,hi,ha,hne,mem_insert,mem_erase,h,ne_eq,not_true_eq_false,
      false_and, or_self, true_or, decide_true, decide_false] at h₁ h₂ h₃ h₄
    apply impossible (swap_conflict x y (p j) (p l) (hp _ _ hstep') ?_ ?_ ?_ hr)
    all_goals cases e : b (p l) <;> simp [e] at h₁ h₂ h₃ h₄ <;> simp_all
  · exact different (hb _ hx _ hy j l hstep' h hr)

end VT.Cross
#print axioms VT.Cross.stable_image
