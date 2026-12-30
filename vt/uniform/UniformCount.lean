import VTComposite

/-!
# Counting the free contribution at a specified checksum

A free representative and a translation determine a distinct free set.
Conversely a free set can be encoded by how far it must move to get to
the specified checksum, together with the set reached after that many
steps. Only injectivity and the score increment are needed. This avoids a
separate surjectivity argument for the matching or a choice of inverses.
-/

noncomputable section
namespace VT.Uniform
open Finset VT.Cyclic VT.Comp Del

section Scores
open scoped Fin.CommRing

variable {α : Type*} {m : ℕ} [NeZero m]

private theorem offset_exists (a c : ℕ) :
    ∃ i : Fin m, a + i.val ≡ c [MOD m] := by
  let i := (c : Fin m) - (a : Fin m)
  have he : (a : Fin m) + i = (c : Fin m) := add_sub_cancel _ _
  have he' := congrArg Fin.val he
  rw [Fin.val_add, Fin.val_natCast, Fin.val_natCast, Nat.mod_add_mod] at he'
  exact ⟨i,he'⟩

/-- A score-raising injection on a finite set forces every score class to
have at least the average size. -/
theorem count_score (F : Finset α) (τ : α → α) (score : α → ℕ)
    (hm : ∀ a ∈ F, τ a ∈ F)
    (hi : Set.InjOn τ (↑F))
    (hs : ∀ a ∈ F, score (τ a) ≡ score a + 1 [MOD m])
    (c : ℕ) :
    F.card ≤ (F.filter fun a => score a ≡ c [MOD m]).card * m := by
  classical
  let E := F.filter fun a => score a ≡ c [MOD m]
  have hiter (j : ℕ) (a : α) (ha : a ∈ F) :
      τ^[j] a ∈ F ∧ score (τ^[j] a) ≡ score a + j [MOD m] := by
    induction j with
    | zero => exact ⟨ha, Nat.ModEq.rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hm _ ih.1, (hs _ ih.1).trans (ih.2.add_right 1)⟩
  have hinj (j : ℕ) : Set.InjOn (τ^[j]) (↑F) := by
    induction j with
    | zero => exact fun _ _ _ _ h => h
    | succ j ih =>
      intro a ha b hb he
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at he
      exact ih ha hb (hi (hiter j a ha).1 (hiter j b hb).1 he)
  choose δ hδ using fun a : α => offset_exists (m := m) (score a) c
  suffices F.card ≤ (E ×ˢ (univ : Finset (Fin m))).card by
    simpa only [card_product, card_univ, Fintype.card_fin, E] using this
  apply card_le_card_of_injOn (fun a => (τ^[(δ a).val] a, δ a))
  · intro a ha
    obtain ⟨hm', hs'⟩ := hiter (δ a).val a ha
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hm', hs'.trans (hδ a)⟩, mem_univ _⟩
  · intro a ha b hb he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    rw [he₂] at he₁
    exact hinj _ ha hb he₁

end Scores

section Orbits

variable {m w : ℕ} [NeZero m]

private theorem free_translate {B : Finset (Fin m)} (hb : ¬ Periodic B)
    (d : Fin m) : ¬ Periodic (tl B d) := by
  intro h
  obtain ⟨e, he, het⟩ := (periodic_iff _).mp h
  have hf := congrArg (fun C => tl C (-d)) het
  simp only [tl_tl, add_neg_cancel, tl_zero, add_right_comm d e (-d), zero_add] at hf
  exact hb ((periodic_iff B).mpr ⟨e,he,hf⟩)

private theorem free_representatives_le (m w : ℕ) [NeZero m] :
    ((reps m w).filter (fun B => ¬ Periodic B)).card * m ≤
    (univ.filter fun B : Finset (Fin m) => B.card = w ∧ ¬ Periodic B).card := by
  let R := (reps m w).filter fun B => ¬ Periodic B
  let F := univ.filter fun B : Finset (Fin m) => B.card = w ∧ ¬ Periodic B
  suffices (R ×ˢ (univ : Finset (Fin m))).card ≤ F.card by
    simpa only [card_product, card_univ, Fintype.card_fin, R, F] using this
  apply card_le_card_of_injOn (fun p => tl p.1 p.2)
  · rintro ⟨B,d⟩ hb
    obtain ⟨hb', hap⟩ := mem_filter.mp (mem_product.mp hb).1
    exact mem_filter.mpr ⟨mem_univ _, (card_tl B d).trans (mem_reps.mp hb').1,
      free_translate hap d⟩
  · rintro ⟨B,d⟩ hb ⟨C,e⟩ hc he
    obtain ⟨hb', hap⟩ := mem_filter.mp (mem_product.mp hb).1
    have hc' := (mem_filter.mp (mem_product.mp hc).1).1
    change tl B d = tl C e at he
    have hbc : tl B (d - e) = C := by
      rw [sub_eq_add_neg, ← tl_tl, he, tl_tl, add_neg_cancel, tl_zero]
    have heq : B = C := rep_unique (mem_reps.mp hb').2 (mem_reps.mp hc').2 hbc
    have hde : d = e := by
      by_contra hne
      exact hap ((periodic_iff B).mpr ⟨d-e, sub_ne_zero.mpr hne, hbc.trans heq.symm⟩)
    exact Prod.ext heq hde

private theorem compatible_le (m w c : ℕ) [NeZero m] :
    ((reps m w).filter (fun B => Compat B c)).card ≤
    ((reps m w).filter (fun B => ¬ Periodic B)).card +
    ((reps m w).filter (fun B => Periodic B ∧ Compat B c)).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro B hB
  obtain ⟨hr, hc⟩ := mem_filter.mp hB
  by_cases hp : Periodic B
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,hp,hc⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,hp⟩)

end Orbits

variable {n w : ℕ}

/-- A lift on aperiodic sets suffices for Hall's inequality with precisely
the available loss from compatible periodic representatives. -/
theorem grade_hall_free (hn : 0 < n) (ho : Odd w) (_hl : w < n+1)
    (τ : Finset (Fin (n+1)) → Finset (Fin (n+1)))
    (ht : ∀ B, B.card = w → ¬ Periodic B →
      (τ B).card = w ∧ ¬ Periodic (τ B) ∧
      ∃ i ∈ B, i+1 ∉ B ∧ τ B = insert (i+1) (B.erase i))
    (hinj : ∀ B C, B.card = w → C.card = w → ¬ Periodic B → ¬ Periodic C →
      τ B = τ C → B = C)
    (c : ℕ) : GradeHallDef n w c := by
  intro S T hL hs hp
  let F := univ.filter fun B : Finset (Fin (n+1)) => B.card = w ∧ ¬ Periodic B
  let r := fun B => score (proj (τ B))
  let E := F.filter fun B => r B ≡ c [MOD n+1]
  let R := (reps (n+1) w).filter fun B => ¬ Periodic B
  let P := (reps (n+1) w).filter fun B => Periodic B ∧ Compat B c
  have hF {B} (hB : B ∈ F) : B.card = w ∧ ¬ Periodic B := (mem_filter.mp hB).2
  have hodd {B} (hB : B ∈ F) : Odd B.card := (hF hB).1.symm ▸ ho
  have hm (B) (hB : B ∈ F) : τ B ∈ F := by
    obtain ⟨he, hn', _⟩ := ht B (hF hB).1 (hF hB).2
    exact mem_filter.mpr ⟨mem_univ _,he,hn'⟩
  have hi : Set.InjOn τ (↑F) := fun B hB C hC =>
    hinj B C (hF hB).1 (hF hC).1 (hF hB).2 (hF hC).2
  have hpred (B) (hB : B ∈ F) : Pred n (proj B) (proj (τ B)) := by
    obtain ⟨_, _, i, hbi, hni, hh⟩ := ht B (hF hB).1 (hF hB).2
    exact ⟨B,hodd hB,rfl,i,hbi,hni,congrArg proj hh.symm⟩
  have hstep (B) (hB : B ∈ F) : r (τ B) ≡ r B + 1 [MOD n+1] :=
    (pred_spec hn (hpred (τ B) (hm B hB))).2.2.1
  have hlow : R.card ≤ E.card := by
    have h₁ : R.card * (n+1) ≤ F.card := free_representatives_le (n+1) w
    have h₂ : F.card ≤ E.card * (n+1) := count_score F τ r hm hi hstep c
    exact Nat.le_of_mul_le_mul_right (h₁.trans h₂) (Nat.succ_pos _)
  let inside := fun B => proj (τ B) ∈ S
  have hleft : (E.filter inside).card ≤ T.card := by
    apply card_le_card_of_injOn proj
    · intro B hB
      obtain ⟨he, hin⟩ := mem_filter.mp hB
      exact hp _ _ hin (hpred B (mem_filter.mp he).1)
    · intro B hB C hC he
      exact proj_inj (hodd (mem_filter.mp (mem_filter.mp hB).1).1)
        (hodd (mem_filter.mp (mem_filter.mp hC).1).1) he
  have hright : (E.filter (fun B => ¬inside B)).card ≤ (Cyclic.slice n w c \ S).card := by
    apply card_le_card_of_injOn (fun B => proj (τ B))
    · intro B hB
      obtain ⟨he, hout⟩ := mem_filter.mp hB
      obtain ⟨hB', hr⟩ := mem_filter.mp he
      have ht' := hm B hB'
      exact mem_sdiff.mpr ⟨mem_slice.mpr ⟨proj_length _,
        (proj_layer _ (hodd ht')).trans (hF ht').1, hr⟩, hout⟩
    · intro B hB C hC he
      have hB' := (mem_filter.mp (mem_filter.mp hB).1).1
      have hC' := (mem_filter.mp (mem_filter.mp hC).1).1
      exact hi hB' hC' (proj_inj (hodd (hm B hB')) (hodd (hm C hC')) he)
  have hpart := card_filter_add_card_filter_not (s := E) inside
  have hsub : S ⊆ Cyclic.slice n w c :=
    fun z hz => mem_slice.mpr ⟨mem_words.mp (hL hz), hs z hz⟩
  have hdiff := card_sdiff_add_card_eq_card hsub
  have hbound : (Cyclic.slice n w c).card ≤ R.card + P.card :=
    (slice_le_compat ho c).trans (compatible_le _ _ _)
  change S.card ≤ T.card + P.card
  omega

end VT.Uniform

#print axioms VT.Uniform.count_score
#print axioms VT.Uniform.grade_hall_free
