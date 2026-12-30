import UniformBox
import UniformLift
import UniformCount
import VTBridge

/-! All lengths. The final counting argument is adapted from
VTComposite.layer_bound_comp, using the uniform free-orbit matching. -/
namespace VT.Uniform
open Del Finset VT.Cyclic VT.Grade VT.Comp VT.Sloane
variable {n : ℕ}

theorem layer_bound_all {w : ℕ} (hw : w ≤ n+1) (ho : Odd w)
    {C : Finset VT.Word} (L : C ⊆ words Bool n) (hc : Correct C) (h : Adjacent n w C) :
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
    obtain ⟨hl, hw, he, y, hy, hy'⟩ := pred_spec hn hx
    have hzC := (mem_filter.mp (mem_sdiff.mp hz).1).1
    have hb : x ∈ B := mem_slice.mpr ⟨hl, hw.trans (hwt z hz).1,
      Nat.ModEq.add_right_cancel' 1 (he.symm.trans (hwt z hz).2)⟩
    exact mem_sdiff.mpr ⟨hb, fun hA => (mem_sdiff.mp hz).2
      ((hc x (mem_filter.mp hA).1 z hzC y hy hy') ▸ hb)⟩
  have hcount : B.card +
      ((reps (n+1) w).filter (fun K => Periodic K ∧ Compat K (a+1))).card ≤
      (slice n w 0).card := count_bound ho a
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm] at h₂
  show A.card ≤ (slice n w 0).card
  omega

/-- Two cyclic neighbors, chosen independently in each pair of weights. -/
theorem adjacent_bound {C : Finset VT.Word} (L : C ⊆ words Bool n) (hc : Correct C)
    (h : ∀ w ≤ n+1, Odd w → Adjacent n w C) : C.card ≤ (zero n).card :=
  layer_comparison L fun w hw ho => layer_bound_all hw ho L hc (h w hw ho)

/-- Erase-index formulation. No restrictions on length or on the prime divisors. -/
theorem adjacent_erase_bound (C : Finset (Fin n → Bool)) (hc : CorrectsSingleDeletion C)
    (h : ∀ j : ℕ, ∃ a : ℕ, ∀ x ∈ C,
      (∑ i, (x i).toNat) = 2*j ∨ (∑ i, (x i).toNat) = 2*j + 1 →
      (∑ i, if x i then i.val + 1 else 0) ≡ a [MOD n+1] ∨
      (∑ i, if x i then i.val + 1 else 0) ≡ a+1 [MOD n+1]) :
    C.card ≤ (vtZero n).card := by
  rw [card_vtZero, ← card_asWords C]
  refine adjacent_bound (asWords_subset C) ((correct_iff C).mp hc) ?_
  rintro w _ ⟨j,rfl⟩
  obtain ⟨a,ha⟩ := h j
  refine ⟨a,?_⟩
  intro x hx hl
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [score_ofFn]
  apply ha y hy
  unfold layer at hl
  rw [wt_ofFn] at hl
  split at hl <;> omega

/-- In particular, a single fixed adjacent pair at all weights. -/
theorem fixed_pair_bound (C : Finset (Fin n → Bool)) (hc : CorrectsSingleDeletion C)
    (a : ℕ) (h : ∀ x ∈ C,
      (∑ i, if x i then i.val + 1 else 0) ≡ a [MOD n+1] ∨
      (∑ i, if x i then i.val + 1 else 0) ≡ a+1 [MOD n+1]) :
    C.card ≤ (vtZero n).card :=
  adjacent_erase_bound C hc (fun _ => ⟨a,fun x hx _ => h x hx⟩)

/-- A strictly larger code must violate adjacency within one weight pair. -/
theorem necessary_mixing (C : Finset (Fin n → Bool)) (hc : CorrectsSingleDeletion C)
    (h : (vtZero n).card < C.card) : ∃ j : ℕ, ∀ a : ℕ, ∃ x ∈ C,
      ((∑ i, (x i).toNat) = 2*j ∨ (∑ i, (x i).toNat) = 2*j + 1) ∧
      ¬ (∑ i, if x i then i.val + 1 else 0) ≡ a [MOD n+1] ∧
      ¬ (∑ i, if x i then i.val + 1 else 0) ≡ a+1 [MOD n+1] := by
  by_contra! he
  apply (not_le_of_gt h)
  apply adjacent_erase_bound C hc
  intro j
  obtain ⟨a,ha⟩ := he j
  exact ⟨a,fun x hx hw => or_iff_not_imp_left.mpr (ha x hx hw)⟩

end VT.Uniform

#print VT.Sloane.CorrectsSingleDeletion
#print VT.Sloane.vtZero
#check @VT.Uniform.adjacent_erase_bound
#print axioms VT.Uniform.layer_bound_all
#print axioms VT.Uniform.adjacent_bound
#print axioms VT.Uniform.adjacent_erase_bound
#print axioms VT.Uniform.fixed_pair_bound
#print axioms VT.Uniform.necessary_mixing
#print axioms VT.Sloane.vtZero_correct
