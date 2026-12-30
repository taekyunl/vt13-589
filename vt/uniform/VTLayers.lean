import VTHall

/-! Every allowed odd layer is compared separately. Different layers
may use different adjacent pairs of modular checksums. -/
namespace VT.Cyclic
open Del Finset

variable {n w : ℕ}

def slice (n w a : ℕ) : Finset Word :=
  (words Bool n).filter (fun x => layer x = w ∧ score x % (n+1) = a % (n+1))

theorem mem_slice {x : Word} {a : ℕ} : x ∈ slice n w a ↔
    x.length = n ∧ layer x = w ∧ score x ≡ a [MOD n+1] := by
  simp only [slice,mem_filter,mem_words,Nat.ModEq]

theorem pred_spec (hn : 0 < n) {x z : Word} (h : Pred n x z) :
    x.length = n ∧ layer x = layer z ∧ score z ≡ score x + 1 [MOD n+1] ∧
      ∃ y ∈ ball x, y ∈ ball z := by
  obtain ⟨s,hs,rfl,i,hi,ha,rfl⟩ := h
  refine ⟨proj_length _,?_,hop hn s i hi ha⟩
  have e : (insert (i+1) (s.erase i)).card = s.card := by
    rw [card_insert_of_notMem (fun h => ha (mem_erase.mp h).2),card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega
  rw [proj_layer _ hs, proj_layer _ (by rw [e]; exact hs),e]

def HallAt (n w : ℕ) : Prop :=
  ∀ S T : Finset Word, S ⊆ words Bool n → (∀ z ∈ S, layer z = w) →
  (∀ x z, z ∈ S → Pred n x z → x ∈ T) → S.card ≤ T.card

theorem shift_le (hn : 0 < n) (H : HallAt n w) (a : ℕ) :
    (slice n w (a+1)).card ≤ (slice n w a).card := by
  refine H _ _ (filter_subset _ _) (fun z hz => (mem_slice.mp hz).2.1) ?_
  intro x z hz hx
  obtain ⟨hl,hw,he,_⟩ := pred_spec hn hx
  obtain ⟨_,hw',he'⟩ := mem_slice.mp hz
  exact mem_slice.mpr ⟨hl, hw.trans hw', Nat.ModEq.add_right_cancel' 1 (he.symm.trans he')⟩

theorem shift_zero_le (hn : 0 < n) (H : HallAt n w) (a : ℕ) :
    (slice n w a).card ≤ (slice n w 0).card := by
  induction a with
  | zero => exact le_rfl
  | succ a ih => exact le_trans (shift_le hn H a) ih

def Adjacent (n w : ℕ) (C : Finset Word) : Prop :=
  ∃ a : ℕ, ∀ x ∈ C, layer x = w →
    score x ≡ a [MOD n+1] ∨ score x ≡ a+1 [MOD n+1]

theorem slice_bound (hn : 0 < n) (H : HallAt n w) {C : Finset Word}
    (L : C ⊆ words Bool n) (hc : Correct C) (h : Adjacent n w C) :
    (C.filter fun x => layer x = w).card ≤ (slice n w 0).card := by
  obtain ⟨a,ha⟩ := h
  let A := C.filter fun x => layer x = w
  let B := slice n w a
  have hsub : A \ B ⊆ words Bool n :=
    fun _ hz => L (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hwt : ∀ z ∈ A \ B, layer z = w :=
    fun _ hz => (mem_filter.mp (mem_sdiff.mp hz).1).2
  have ht : (A \ B).card ≤ (B \ A).card := by
    refine H _ _ hsub hwt ?_
    intro x z hz hx
    obtain ⟨hl,hw,he,y,hy,hy'⟩ := pred_spec hn hx
    have hzC := (mem_filter.mp (mem_sdiff.mp hz).1).1
    have he' := (ha z hzC (hwt z hz)).resolve_left (fun h₀ =>
      (mem_sdiff.mp hz).2 (mem_slice.mpr ⟨mem_words.mp (L hzC),hwt z hz,h₀⟩))
    have hb : x ∈ B := mem_slice.mpr ⟨hl,hw.trans (hwt z hz),
      Nat.ModEq.add_right_cancel' 1 (he.symm.trans he')⟩
    exact mem_sdiff.mpr ⟨hb,fun hA => (mem_sdiff.mp hz).2
      ((hc x (mem_filter.mp hA).1 z hzC y hy hy') ▸ hb)⟩
  refine le_trans (show A.card ≤ B.card from ?_) (shift_zero_le hn H a)
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm] at h₂
  omega

theorem sum_layers {C : Finset Word} (L : C ⊆ words Bool n) :
    C.card = ∑ w ∈ range (n+2), (C.filter fun x => layer x = w).card := by
  refine card_eq_sum_card_fiberwise (f:=layer) ?_
  intro x hx
  have := wt_le x
  have := mem_words.mp (L hx)
  rw [mem_coe,mem_range]
  unfold layer
  split <;> omega

theorem slice_zero (n w : ℕ) :
    ((zero n).filter fun x => layer x = w) = slice n w 0 := by
  ext x
  simp [slice,and_assoc,and_comm]

theorem layer_comparison {C : Finset Word} (L : C ⊆ words Bool n)
    (H : ∀ w ≤ n+1, Odd w → (C.filter fun x => layer x = w).card ≤
      (slice n w 0).card) : C.card ≤ (zero n).card := by
  rw [sum_layers L,sum_layers (show zero n ⊆ words Bool n from filter_subset _ _)]
  refine sum_le_sum fun w hw => ?_
  rw [slice_zero]
  by_cases ho : Odd w
  · exact H w (by have := mem_range.mp hw; omega) ho
  refine le_trans (le_of_eq (card_eq_zero.mpr ?_)) (Nat.zero_le _)
  ext x
  simp only [mem_filter,notMem_empty,iff_false]
  rintro ⟨_,rfl⟩
  apply ho
  unfold layer
  simp only [Nat.odd_iff]
  split <;> omega

/-- If n+1 is a power of two, an arbitrary number of exchanges cannot
improve on VT zero when each pair of weights (2j,2j+1) uses at most
two cyclically adjacent checksums. The pair may depend on j. -/
theorem dyadic_bound (hn : 0 < n) (hk : ∃ k : ℕ, n+1 = 2^k)
    {C : Finset Word} (L : C ⊆ words Bool n) (hc : Correct C)
    (h : ∀ w ≤ n+1, Odd w → Adjacent n w C) : C.card ≤ (zero n).card := by
  refine layer_comparison L fun w hw ho => slice_bound hn ?_ L hc (h w hw ho)
  exact fun S T hS _ hT => pred_bound hn hk S T hS hT

end VT.Cyclic
#print axioms VT.Cyclic.slice_bound
#print axioms VT.Cyclic.dyadic_bound
