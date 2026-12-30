import CrossPath
/-! The group comparison uses only single hops. The counting argument in
layer_stable adapts VT.Uniform.layer_bound_all with the weaker hypothesis. -/
namespace VT.Cross
open Del Finset VT.Cyclic VT.Grade VT.Comp VT.Sloane VT.Uniform
variable {n : ℕ}

theorem layer_stable {w : ℕ} (hw : w ≤ n+1) (ho : Odd w)
    {C : Finset VT.Word} (L : C ⊆ words Bool n) (hc : Stable n C) (h : Adjacent n w C) :
    (C.filter fun x => layer x = w).card ≤ (slice n w 0).card := by
  rcases hw.eq_or_lt with rfl | hl
  · exact top_slice' ho L
  have hn : 0 < n := by have := ho.pos; omega
  obtain ⟨τ,ht,hinj⟩ := free_lift ho.pos hl (box_all ho (Nat.sub_pos_of_lt hl))
  obtain ⟨a, ha⟩ := h
  let A := C.filter fun x => layer x = w
  let B := slice n w a
  have hsub : A \ B ⊆ words Bool n :=
    fun _ hz => L (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hwt : ∀ z ∈ A \ B, layer z = w ∧ score z ≡ a+1 [MOD n+1] := by
    intro z hz
    have hzC := (mem_filter.mp (mem_sdiff.mp hz).1).1
    have hl := (mem_filter.mp (mem_sdiff.mp hz).1).2
    exact ⟨hl, (ha z hzC hl).resolve_left (fun h0 =>
      (mem_sdiff.mp hz).2 (mem_slice.mpr ⟨mem_words.mp (L hzC), hl, h0⟩))⟩
  have ht : (A \ B).card ≤ (B \ A).card +
      ((reps (n+1) w).filter (fun K => Periodic K ∧ Compat K (a+1))).card := by
    refine grade_hall_free hn ho hl τ ht hinj (a+1) _ _ hsub hwt ?_
    intro x z hz hx
    obtain ⟨hl, hw, he, _⟩ := pred_spec hn hx
    have hzC := (mem_filter.mp (mem_sdiff.mp hz).1).1
    have hb : x ∈ B := mem_slice.mpr ⟨hl, hw.trans (hwt z hz).1,
      Nat.ModEq.add_right_cancel' 1 (he.symm.trans (hwt z hz).2)⟩
    exact mem_sdiff.mpr ⟨hb, fun hA => hc x (mem_filter.mp hA).1 z hzC hx⟩
  have hcount : B.card +
      ((reps (n+1) w).filter (fun K => Periodic K ∧ Compat K (a+1))).card ≤
      (slice n w 0).card := count_bound ho a
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm] at h₂
  show A.card ≤ (slice n w 0).card
  omega


theorem stable_bound {A : Finset VT.Word} (hL : A ⊆ words Bool n)
    (hs : Stable n A) (ha : ∀ w ≤ n+1, Odd w → Adjacent n w A) :
    A.card ≤ (zero n).card :=
  layer_comparison hL (fun w hw ho => layer_stable hw ho hL hs (ha w hw ho))

theorem masked_bound (C : Finset (Vec n)) (hc : CorrectsSingleDeletion C)
    (p : Equiv.Perm (Fin n)) (b : Vec n) (hp : Short p) (hb : Seam C p b)
    (ha : ∀ w ≤ n+1, Odd w → Adjacent n w (C.image (encode p b))) :
    C.card ≤ (vtZero n).card := by
  rw [card_vtZero, ← card_image_of_injective C (encode_inj p b)]
  apply stable_bound _ (stable_image hc hp hb) ha
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  simp [encode]

def group (x : Vec n) := layer (List.ofFn x)

theorem order_group (p : Equiv.Perm (Fin n)) (x : Vec n) :
    layer (encode p (fun _ => false) x) = group x := by
  have h : wt (encode p (fun _ => false) x) = wt (List.ofFn x) := by
    simp only [encode,Bool.xor_false,wt_ofFn]
    exact Equiv.sum_comp p fun i => (x i).toNat
  simp only [group,layer,h]

/-- Each weight pair may use its own permutation of the physical sites.
    Consecutive sites in the permutation can be separated by one bit. -/
theorem path_bound (C : Finset (Vec n)) (hc : CorrectsSingleDeletion C)
    (ha : ∀ w ≤ n+1, Odd w → ∃ p : Equiv.Perm (Fin n), Short p ∧
      ∃ a, ∀ x ∈ C, group x = w →
        (∑ i : Fin n, if x (p i) then i.val+1 else 0) ≡ a [MOD n+1] ∨
        (∑ i : Fin n, if x (p i) then i.val+1 else 0) ≡ a+1 [MOD n+1]) :
    C.card ≤ (vtZero n).card := by
  rw [card_vtZero, ← card_asWords C]
  apply layer_comparison (asWords_subset C)
  intro w hw ho
  obtain ⟨p,hp,a,ha⟩ := ha w hw ho
  let b : Vec n := fun _ => false
  have hb : Seam C p b := by intro x hx y hy i j hi h; exact (h rfl).elim
  have hL : C.image (encode p b) ⊆ words Bool n := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    simp [encode]
  have eq : ((asWords C).filter fun z => layer z = w).card =
      ((C.image (encode p b)).filter fun z => layer z = w).card := by
    unfold asWords
    rw [filter_image, filter_image, card_image_of_injective _ List.ofFn_injective,
      card_image_of_injective _ (encode_inj p b)]
    simp only [b,order_group,group]
  rw [eq]
  apply layer_stable hw ho hL (stable_image hc hp hb)
  refine ⟨a,?_⟩
  intro z hz h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  rw [order_group] at h
  simpa only [b,encode,Bool.xor_false,score_ofFn] using ha x hx h

end VT.Cross
#print axioms VT.Cross.layer_stable
#print axioms VT.Cross.masked_bound
#print axioms VT.Cross.path_bound
