import VTCount
import VTArith

/-! Theorem 1.3 (composite lengths), end to end.
Hall's inequality with deficiency (Proposition 7.9), the layer bound, and the
final comparison with the zero class. -/
noncomputable section
namespace VT.Comp
open Finset Del VT VT.Cyclic VT.Grade Equiv

section Hall
variable {n w : ℕ}

/-- Hall's inequality with deficiency δ(c), the number of periodic
representatives compatible with c. -/
def GradeHallDef (n w c : ℕ) : Prop :=
  ∀ S T : Finset Word, S ⊆ words Bool n → (∀ z ∈ S, layer z = w ∧ score z ≡ c [MOD n+1]) →
  (∀ x z, z ∈ S → Pred n x z → x ∈ T) →
  S.card ≤ T.card + ((reps (n+1) w).filter (fun K => Periodic K ∧ Compat K c)).card

theorem grade_hall_def (hn : 0 < n) (hm : VT.CompCond (n+1)) (ho : Odd w) (c : ℕ) :
    GradeHallDef n w c := by
  intro S T L hL H
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, IsPrimitiveRoot θ (n+1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)⟩
  have hm1 : 1 < n+1 := by omega
  obtain ⟨W, hW, hker0⟩ := kernel_bound hθ ho c
    (fun K hv hap => P3_of_cond hθ hm1 hm K hv hap)
  set P := (reps (n+1) w).filter (fun K => Periodic K ∧ Compat K c) with hPdef
  have loc (x : Word) : ∃ t : Fin w → Fin (n+1), x.length = n → layer x = w →
      Function.Injective t ∧ proj (univ.image t) = x := by
    by_cases h : x.length = n ∧ layer x = w
    · obtain ⟨t, ht⟩ := tuple_exists' h.1 h.2
      exact ⟨t, fun _ _ => ht⟩
    exact ⟨fun _ => 0, fun he hl => False.elim (h ⟨he, hl⟩)⟩
  choose repr repr_spec using loc
  let enc : (S → ℂ) →ₗ[ℂ] (T → ℂ) × (P → ℂ) :=
    { toFun := fun f => (fun x => wop W (altC (coeffW n S f)) (repr x.val),
        fun K => ft θ (altC (coeffW n S f)) (sortedTupleC w K.1))
      map_add' := by
        intro f g
        refine Prod.ext (funext fun x => ?_) (funext fun K => ?_)
        · simp only [Prod.fst_add, Pi.add_apply]
          rw [altC_coeffW_add]
          simp only [wop, mul_add, sum_add_distrib]
        · simp only [Prod.snd_add, Pi.add_apply]
          rw [altC_coeffW_add, ft_add]
      map_smul' := by
        intro b f
        refine Prod.ext (funext fun x => ?_) (funext fun K => ?_)
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [altC_coeffW_smul]
          simp only [wop, mul_sum]
          exact sum_congr rfl fun i _ => by ring
        · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [altC_coeffW_smul, ft_smul] }
  have hker : ∀ f, enc f = 0 → f = 0 := by
    intro f hf
    have hf1 : ∀ x : T, wop W (altC (coeffW n S f)) (repr x.val) = 0 :=
      fun x => congrFun (congrArg Prod.fst hf) x
    have hf2 : ∀ K : P, ft θ (altC (coeffW n S f)) (sortedTupleC w K.1) = 0 :=
      fun K => congrFun (congrArg Prod.snd hf) K
    set F := coeffW n S f with hF
    have halt := altC_comp (w := w) F
    have hact : ∀ t, wop W (altC F) t = 0 := by
      intro t
      by_cases ht : Function.Injective t
      · have hod : Odd (univ.image t).card := by
          rwa [card_image_of_injective _ ht, card_univ, Fintype.card_fin]
        by_cases hx : proj (univ.image t) ∈ T
        · obtain ⟨hr, he⟩ := repr_spec _ (proj_length (univ.image t))
            (by rw [proj_layer _ hod, card_image_of_injective _ ht, card_univ, Fintype.card_fin])
          have hor : Odd (univ.image (repr (proj (univ.image t)))).card := by
            rwa [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
          obtain ⟨σ, hσ⟩ := reindexC hr ht (proj_inj hor hod he)
          have h0 : wop W (altC F) (repr (proj (univ.image t))) = 0 := hf1 ⟨_, hx⟩
          rw [hσ, wop_comp hW halt, h0, mul_zero]
        · unfold wop
          refine sum_eq_zero fun i _ => ?_
          by_cases ha : Function.Injective (adv t i)
          · have hz : proj (univ.image (adv t i)) ∉ S :=
              fun h => hx (H _ _ h (adv_pred hn ho t ht i ha))
            rw [altC_eq_zero F (by simp [hF, coeffW, hz]), mul_zero]
          · rw [altC_collision F ha, mul_zero]
      · exact wop_collision hW halt ht
    have hzero : altC (w := w) F = 0 := by
      apply hker0 _ halt (coeffW_graded hL f) hact
      intro K hK hp hc
      exact hf2 ⟨K, mem_filter.mpr ⟨hK, hp, hc⟩⟩
    exact coeffW_zero L (fun z hz => (hL z hz).1) f hzero
  have hinj : Function.Injective enc := (injective_iff_map_eq_zero enc).mpr hker
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] using hle

end Hall

section Bound
variable {n : ℕ}

theorem layer_bound_comp (hn : 0 < n) (hm : VT.CompCond (n+1)) {w : ℕ} (ho : Odd w)
    {C : Finset Word} (L : C ⊆ words Bool n) (hc : Correct C) (h : Adjacent n w C) :
    (C.filter fun x => layer x = w).card ≤ (slice n w 0).card := by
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
    refine grade_hall_def hn hm ho (a+1) _ _ hsub hwt ?_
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

/-- Theorem 1.3: if n+1 satisfies one of the conditions (i)-(iv), a single
deletion correcting code whose odd layers each lie in two adjacent VT classes
is no larger than the zero class. -/
theorem composite_class_bound (hn : 0 < n) (hm : VT.CompCond (n+1))
    {C : Finset Word} (L : C ⊆ words Bool n) (hc : Correct C)
    (h : ∀ w ≤ n+1, Odd w → Adjacent n w C) : C.card ≤ (zero n).card :=
  layer_comparison L fun w hw ho => layer_bound_comp hn hm ho L hc (h w hw ho)

/-- Corollary: a code inside two adjacent VT classes, composite lengths. -/
theorem composite_adjacent_classes (hn : 0 < n) (hm : VT.CompCond (n+1))
    {C : Finset Word} (L : C ⊆ words Bool n) (hc : Correct C) (a : ℕ)
    (hC : ∀ x ∈ C, score x ≡ a [MOD n+1] ∨ score x ≡ a+1 [MOD n+1]) :
    C.card ≤ (zero n).card :=
  composite_class_bound hn hm L hc (fun _ _ _ => ⟨a, fun x hx _ => hC x hx⟩)

end Bound
end VT.Comp

#print axioms VT.Comp.grade_hall_def
#print axioms VT.Comp.composite_class_bound
#print axioms VT.Comp.composite_adjacent_classes
