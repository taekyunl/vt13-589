import RigidTransfer

/-! Consequences of the separate, externally computed normalized searches.
All numerical upper bounds in this module carry their hypotheses explicitly. -/
namespace VT.Normal13
open Del Finset
variable {C : Finset Word}

def Bill (d b : ℕ) : Prop :=
  ∀ Z : Finset Word, Z ⊆ words Bool 13 → Correct Z → Normal Z →
    Z.card * 100000000 + (missing 12 Z).card * d ≤ b

theorem transfer_bill (L : C ⊆ words Bool 13) (H : Correct C)
    {d b : ℕ} (hd : d ≤ 100000000) (h : Bill d b) :
    C.card * 100000000 + (missing 12 C).card * d ≤ b := by
  obtain ⟨l,k,m,hc,_⟩ := transfer L H
  have hz := h (normalize C) l k m
  have h₁ := Nat.mul_le_mul_right d (transfer_total L H)
  have h₂ := Nat.mul_le_mul_right (100000000-d) hc
  have h₃ : ∀ n : ℕ, n*d + n*(100000000-d) = n*100000000 :=
    fun n => by rw [← Nat.mul_add, Nat.add_sub_of_le hd]
  rw [Nat.add_mul,Nat.add_mul] at h₁
  have hh := Nat.add_le_add h₁ h₂
  rw [add_right_comm (C.card*d),h₃ C.card,add_right_comm ((normalize C).card*d),
    h₃ (normalize C).card] at hh
  exact hh.trans hz

theorem conditional_caps (L : C ⊆ words Bool 13) (H : Correct C)
    (h73 : Bill 7300000 (59366744060 - 2*60373001))
    (h78 : Bill 7800000 (59386140324 - 2*55400001)) :
    (587 ≤ C.card → (missing 12 C).card ≤ 73) ∧
    (588 ≤ C.card → (missing 12 C).card ≤ 60) ∧
    (589 ≤ C.card → (missing 12 C).card ≤ 47) ∧
    (590 ≤ C.card → (missing 12 C).card ≤ 33) ∧
    (591 ≤ C.card → (missing 12 C).card ≤ 19) := by
  have ha := transfer_bill L H (by decide) h73
  have hb := transfer_bill L H (by decide) h78
  omega

def endHoles (C : Finset Word) : ℕ :=
  min ((missing 12 C).filter fun y => wt y ≤ 3).card
      ((missing 12 C).filter fun y => 9 ≤ wt y).card

theorem endHoles_mono {Z : Finset Word} (h : missing 12 C ⊆ missing 12 Z) :
    endHoles C ≤ endHoles Z := by
  unfold endHoles
  exact min_le_min (card_le_card (filter_subset_filter _ h)) (card_le_card (filter_subset_filter _ h))

theorem conditional_end591 (L : C ⊆ words Bool 13) (H : Correct C) (hc : 591 ≤ C.card)
    (hb : ∀ Z : Finset Word, Z ⊆ words Bool 13 → Correct Z → Z.card ≤ 591)
    (hf : ∀ Z : Finset Word, Z ⊆ words Bool 13 → Correct Z → Normal Z →
      Z.card = 591 → endHoles Z ≤ 7) : endHoles C ≤ 7 := by
  obtain ⟨Z,l,h,m,e,sub⟩ := normalize591 L H hc hb
  have he : Z.card = 591 := e.trans (Nat.le_antisymm (hb C L H) hc)
  exact (endHoles_mono sub).trans (hf Z l h m he)

#print axioms transfer_bill
#print axioms conditional_caps
#print axioms conditional_end591
end VT.Normal13
