import VTKernel

/-! The counting step of Section 7 (Lemma 7.10).
For odd w, |slice a| is at most the number of representatives compatible
with a, the representatives compatible with a and the periodic ones
compatible with a+1 are disjoint, and the number of all representatives is
at most |slice 0|. Hence |slice a| + δ(a+1) ≤ |slice 0|. The last bound
uses the inverse Fourier transform of the orbit functions. -/
noncomputable section
namespace VT.Comp
open Finset Del VT VT.Cyclic VT.Grade Equiv

variable {m w : ℕ} [NeZero m] {θ : ℂ}

instance (K : Finset (Fin m)) : Decidable (Periodic K) := by
  unfold Periodic; infer_instance

instance (K : Finset (Fin m)) (c : ℕ) : Decidable (Compat K c) := by
  unfold Compat; infer_instance

/-! ### Orbit functions and the inverse transform -/

theorem Xi_alt {c : ℕ} (K : Finset (Fin m)) (κ : Fin w → Fin m) (π : Perm (Fin w)) :
    Xi θ c K (κ ∘ π) = ((π.sign : ℤ) : ℂ) * Xi θ c K κ := by
  unfold Xi
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun σ => ?_
  simp only [Equiv.coe_mulRight]
  have hiff : (κ ∘ π = fun j => sortedTupleC w K (σ j) + d) ↔
      (κ = fun j => sortedTupleC w K ((σ * π⁻¹) j) + d) := by
    constructor
    · intro h
      funext j
      have := congrFun h (π⁻¹ j)
      simpa [Perm.mul_apply] using this
    · intro h
      funext j
      rw [Function.comp_apply, h]
      simp [Perm.mul_apply]
  by_cases h : κ ∘ π = fun j => sortedTupleC w K (σ j) + d
  · rw [if_pos h, if_pos (hiff.mp h), Perm.sign_mul, Perm.sign_inv]
    have hs : ((π.sign : ℤ) : ℂ) * ((π.sign : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or π.sign with hs | hs <;> rw [hs] <;> norm_num
    push_cast
    linear_combination (((σ.sign : ℤ) : ℂ) * θ ^ (c * d.val)) * hs.symm
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]

theorem Xi_transl (K : Finset (Fin m)) (κ : Fin w → Fin m) (e : Fin m) :
    Xi θ 0 K (fun j => κ j + e) = Xi θ 0 K κ := by
  unfold Xi
  refine Fintype.sum_equiv (Equiv.subRight e) _ _ fun d => ?_
  refine sum_congr rfl fun σ _ => ?_
  simp only [Equiv.subRight_apply, zero_mul, pow_zero, mul_one]
  have hiff : ((fun j => κ j + e) = fun j => sortedTupleC w K (σ j) + d) ↔
      (κ = fun j => sortedTupleC w K (σ j) + (d - e)) := by
    constructor
    · intro h
      funext j
      have h1 : κ j + e = sortedTupleC w K (σ j) + d := congrFun h j
      rw [← add_sub_assoc, ← h1, add_sub_cancel_right]
    · intro h
      funext j
      simp only [h, add_assoc, sub_add_cancel]
  exact if_congr hiff rfl rfl

/-- The transform with the inverse root takes translation invariant
functions to functions of grade zero. -/
theorem ift_graded (hθ : IsPrimitiveRoot θ m) (h : (Fin w → Fin m) → ℂ)
    (hinv : ∀ κ (e : Fin m), h (fun j => κ j + e) = h κ) (t : Fin w → Fin m)
    (hne : ft θ⁻¹ h t ≠ 0) : (∑ i, (t i).val) ≡ 0 [MOD m] := by
  have hθi := hθ.inv
  have hθ1 : θ⁻¹ ^ m = 1 := hθi.pow_eq_one
  let sh : (Fin w → Fin m) ≃ (Fin w → Fin m) :=
    { toFun := fun κ j => κ j + 1
      invFun := fun κ j => κ j - 1
      left_inv := fun κ => by funext j; simp
      right_inv := fun κ => by funext j; simp }
  have h1 : ∀ x : ℕ, (1 : Fin m).val * x ≡ x [MOD m] := by
    intro x
    have h0 : (1 : Fin m).val ≡ 1 [MOD m] := by
      rw [Fin.val_one']
      exact Nat.mod_modEq 1 m
    have := Nat.ModEq.mul_right x h0
    rwa [one_mul] at this
  have key : ft θ⁻¹ h t = θ⁻¹ ^ (∑ i, (t i).val) * ft θ⁻¹ h t := by
    unfold ft
    rw [mul_sum]
    symm
    refine Fintype.sum_equiv sh _ _ fun κ => ?_
    change θ⁻¹ ^ (∑ i, (t i).val) * (h κ * ∏ j, θ⁻¹ ^ ((κ j).val * (t j).val)) =
      h (fun j => κ j + 1) * ∏ j, θ⁻¹ ^ ((κ j + 1).val * (t j).val)
    have e2 : ∏ j, θ⁻¹ ^ ((κ j + 1).val * (t j).val) =
        (∏ j, θ⁻¹ ^ ((κ j).val * (t j).val)) * θ⁻¹ ^ (∑ i, (t i).val) := by
      rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      rw [pow_val_add hθ1, pow_congr hθ1 (h1 _)]
    rw [hinv κ 1, e2]
    ring
  have h2 : (1 - θ⁻¹ ^ (∑ i, (t i).val)) * ft θ⁻¹ h t = 0 := by linear_combination key
  have h3 : θ⁻¹ ^ (∑ i, (t i).val) = 1 := by
    have := (mul_eq_zero.mp h2).resolve_right hne
    linear_combination -this
  exact Nat.modEq_zero_iff_dvd.mpr ((hθi.pow_eq_one_iff_dvd _).mp h3)

theorem ft_ift (hθ : IsPrimitiveRoot θ m) (h : (Fin w → Fin m) → ℂ) (v : Fin w → Fin m) :
    ft θ (ft θ⁻¹ h) v = (m : ℂ) ^ w * h v := by
  have o : ∀ a b : Fin m, ∑ k : Fin m, θ ^ (k.val * a.val) * θ⁻¹ ^ (k.val * b.val) =
      if a = b then (m : ℂ) else 0 := by
    intro a b
    rw [← orth hθ a b]
    exact sum_congr rfl fun k _ => by rw [inv_pow]
  have e1 : ft θ (ft θ⁻¹ h) v = ∑ κ : Fin w → Fin m, h κ * ∑ u : Fin w → Fin m,
      ∏ j, (θ ^ ((u j).val * (v j).val) * θ⁻¹ ^ ((u j).val * (κ j).val)) := by
    simp only [ft, sum_mul, mul_sum]
    refine sum_comm.trans (sum_congr rfl fun κ _ => sum_congr rfl fun u _ => ?_)
    rw [prod_mul_distrib]
    have e : ∏ j, θ⁻¹ ^ ((κ j).val * (u j).val) = ∏ j, θ⁻¹ ^ ((u j).val * (κ j).val) :=
      prod_congr rfl fun j _ => by rw [Nat.mul_comm]
    rw [e]
    ring
  have e2 : ∀ κ : Fin w → Fin m, ∑ u : Fin w → Fin m,
      ∏ j, (θ ^ ((u j).val * (v j).val) * θ⁻¹ ^ ((u j).val * (κ j).val)) =
      ∏ j, (if v j = κ j then (m : ℂ) else 0) := by
    intro κ
    rw [← prod_congr rfl fun j _ => o (v j) (κ j), Fintype.prod_sum]
  rw [e1]
  simp_rw [e2]
  rw [sum_eq_single v]
  · rw [prod_congr rfl (fun j _ => if_pos rfl), prod_const, card_univ, Fintype.card_fin, mul_comm]
  · intro u _ huv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
    rw [prod_eq_zero (mem_univ j) (if_neg fun h' => hj h'.symm), mul_zero]
  · intro hv
    exact absurd (mem_univ v) hv

/-- The orbit function of a representative is nonzero at its own listing. -/
theorem Xi_self_ne (ho : Odd w) {K : Finset (Fin m)} (hK : K.card = w) :
    Xi θ 0 K (sortedTupleC w K) ≠ 0 := by
  set κ := sortedTupleC w K with hκdef
  have hκ : Function.Injective κ := sorted_inj hK
  have inner : ∀ d : Fin m, (∑ σ : Perm (Fin w),
      if κ = (fun j => κ (σ j) + d) then ((σ.sign : ℤ) : ℂ) * θ ^ (0 * d.val) else 0) =
      if (∃ σ : Perm (Fin w), κ = fun j => κ (σ j) + d) then 1 else 0 := by
    intro d
    by_cases hex : ∃ σ : Perm (Fin w), κ = fun j => κ (σ j) + d
    · obtain ⟨σ₀, h₀⟩ := hex
      rw [if_pos ⟨σ₀, h₀⟩, sum_eq_single σ₀]
      · rw [if_pos h₀, zero_mul, pow_zero, mul_one]
        have hσ : (fun j => κ j + -d) = κ ∘ σ₀ := by
          funext j
          rw [Function.comp_apply]
          have h1 : κ j = κ (σ₀ j) + d := congrFun h₀ j
          rw [h1, add_neg_cancel_right]
        have hd : tl (univ.image κ) (-d) = univ.image κ := by
          rw [tl_image, hσ, ← image_image, image_univ_of_surjective σ₀.surjective]
        rw [sign_stab ho hκ hd hσ]
        simp
      · intro σ _ hne
        rw [if_neg]
        intro h
        apply hne
        apply comp_inj hκ
        funext j
        have h1 : κ j = κ (σ j) + d := congrFun h j
        have h2 : κ j = κ (σ₀ j) + d := congrFun h₀ j
        exact add_right_cancel (h1.symm.trans h2)
      · simp
    · rw [if_neg hex]
      exact sum_eq_zero fun σ _ => if_neg fun h => hex ⟨σ, h⟩
  unfold Xi
  rw [← hκdef, sum_congr rfl fun d _ => inner d, sum_boole]
  have hpos : 0 < (univ.filter fun d : Fin m => ∃ σ : Perm (Fin w),
      κ = fun j => κ (σ j) + d).card := by
    apply card_pos.mpr
    exact ⟨0, mem_filter.mpr ⟨mem_univ _, 1, by funext j; simp⟩⟩
  exact_mod_cast hpos.ne'

/-! ### Words and tuples -/

section Words
variable {n : ℕ}

def coeffW (n : ℕ) (S : Finset Word) (f : S → ℂ) (s : Finset (Fin (n+1))) : ℂ :=
  if h : proj s ∈ S then f ⟨proj s, h⟩ else 0

theorem altC_coeffW_add (S : Finset Word) (f g : S → ℂ) :
    altC (w := w) (coeffW n S (f + g)) =
      fun t => altC (coeffW n S f) t + altC (coeffW n S g) t := by
  funext t
  unfold altC coeffW
  by_cases h : proj (univ.image t) ∈ S <;> simp [h, mul_add]

theorem altC_coeffW_smul (S : Finset Word) (a : ℂ) (f : S → ℂ) :
    altC (w := w) (coeffW n S (a • f)) = fun t => a * altC (coeffW n S f) t := by
  funext t
  unfold altC coeffW
  by_cases h : proj (univ.image t) ∈ S <;> simp [h]
  ring

theorem coeffW_graded {S : Finset Word} {c : ℕ}
    (hL : ∀ z ∈ S, layer z = w ∧ score z ≡ c [MOD n+1]) (f : S → ℂ)
    (t : Fin w → Fin (n+1)) (hne : altC (coeffW n S f) t ≠ 0) :
    (∑ i, (t i).val) ≡ c [MOD n+1] := by
  by_cases ht : Function.Injective t
  · have hF : coeffW n S f (univ.image t) ≠ 0 := (altC_ne_iff _ ht).mp hne
    have hmem : proj (univ.image t) ∈ S := by
      by_contra hn'
      exact hF (by simp [coeffW, hn'])
    have hs := (hL _ hmem).2
    rw [score_proj, sum_image (fun a _ b _ h => ht h)] at hs
    exact hs
  · exact absurd (altC_collision _ ht) hne

theorem coeffW_zero {S : Finset Word} (L : S ⊆ words Bool n) (hL : ∀ z ∈ S, layer z = w)
    (f : S → ℂ) (h : altC (w := w) (coeffW n S f) = 0) : f = 0 := by
  funext x
  obtain ⟨t, ht, he⟩ := tuple_exists' (mem_words.mp (L x.property)) (hL x.val x.property)
  have hv : altC (coeffW n S f) t = 0 := congrFun h t
  have hz : coeffW n S f (univ.image t) = 0 := by
    by_contra hne
    exact (altC_ne_iff _ ht).mpr hne hv
  have hmem : proj (univ.image t) ∈ S := he ▸ x.property
  simp only [coeffW, dif_pos hmem] at hz
  have hx : (⟨proj (univ.image t), hmem⟩ : S) = x := Subtype.ext he
  rw [hx] at hz
  simpa using hz

/-- |slice a| is at most the number of representatives compatible with a. -/
theorem slice_le_compat (ho : Odd w) (a : ℕ) :
    (slice n w a).card ≤ ((reps (n+1) w).filter (fun K => Compat K a)).card := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, IsPrimitiveRoot θ (n+1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)⟩
  set S := slice n w a with hSdef
  set P := (reps (n+1) w).filter (fun K => Compat K a) with hPdef
  have hL : ∀ z ∈ S, layer z = w ∧ score z ≡ a [MOD n+1] :=
    fun z hz => ⟨(mem_slice.mp hz).2.1, (mem_slice.mp hz).2.2⟩
  have L : S ⊆ words Bool n := fun z hz => mem_words.mpr (mem_slice.mp hz).1
  let enc : (S → ℂ) →ₗ[ℂ] (P → ℂ) :=
    { toFun := fun f K => ft θ (altC (coeffW n S f)) (sortedTupleC w K.1)
      map_add' := by
        intro f g
        funext K
        simp only [Pi.add_apply]
        rw [altC_coeffW_add, ft_add]
      map_smul' := by
        intro b f
        funext K
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [altC_coeffW_smul, ft_smul] }
  have hker : ∀ f, enc f = 0 → f = 0 := by
    intro f hf
    have halt := altC_comp (w := w) (coeffW n S f)
    have hgr := coeffW_graded hL f
    apply coeffW_zero L (fun z hz => (hL z hz).1) f
    apply ft_zero_of_reps hθ _ halt hgr
    intro K hK
    by_cases hc : Compat K a
    · exact congrFun hf ⟨K, mem_filter.mpr ⟨hK, hc⟩⟩
    · exact ft_rep_noncompat hθ ho _ halt hgr (mem_reps.mp hK).1 hc
  have hinj : Function.Injective enc := (injective_iff_map_eq_zero enc).mpr hker
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using hle

/-- The number of representatives is at most |slice 0|. -/
theorem reps_le_slice0 (ho : Odd w) : (reps (n+1) w).card ≤ (slice n w 0).card := by
  classical
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, IsPrimitiveRoot θ (n+1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)⟩
  set R := reps (n+1) w with hRdef
  set S := slice n w 0 with hSdef
  have loc (x : Word) : ∃ t : Fin w → Fin (n+1), x.length = n → layer x = w →
      Function.Injective t ∧ proj (univ.image t) = x := by
    by_cases h : x.length = n ∧ layer x = w
    · obtain ⟨t, ht⟩ := tuple_exists' h.1 h.2
      exact ⟨t, fun _ _ => ht⟩
    exact ⟨fun _ => 0, fun he hl => False.elim (h ⟨he, hl⟩)⟩
  choose repr repr_spec using loc
  let G : Finset (Fin (n+1)) → (Fin w → Fin (n+1)) → ℂ := fun K => ft θ⁻¹ (Xi θ 0 K)
  have Galt : ∀ K t (σ : Perm (Fin w)), G K (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * G K t :=
    fun K t σ => ft_perm θ⁻¹ _ (fun κ π => Xi_alt K κ π) t σ
  have Ggr : ∀ K t, G K t ≠ 0 → (∑ i, (t i).val) ≡ 0 [MOD n+1] :=
    fun K t h => ift_graded hθ _ (fun κ e => Xi_transl K κ e) t h
  let enc : (R → ℂ) →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun y x => ∑ K : R, y K * G K.1 (repr x.1)
      map_add' := by
        intro y z
        funext x
        simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := by
        intro b y
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc] }
  have hker : ∀ y, enc y = 0 → y = 0 := by
    intro y hy
    let Gy : (Fin w → Fin (n+1)) → ℂ := fun t => ∑ K : R, y K * G K.1 t
    have Gyalt : ∀ t (σ : Perm (Fin w)), Gy (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * Gy t := by
      intro t σ
      simp only [Gy, Galt, mul_sum]
      exact sum_congr rfl fun K _ => by ring
    have hGy : ∀ t, Gy t = 0 := by
      intro t
      by_cases ht : Function.Injective t
      · by_cases hs : (∑ i, (t i).val) ≡ 0 [MOD n+1]
        · have hod : Odd (univ.image t).card := by
            rwa [card_image_of_injective _ ht, card_univ, Fintype.card_fin]
          have hx : proj (univ.image t) ∈ S := by
            refine mem_slice.mpr ⟨proj_length _, ?_, ?_⟩
            · rw [proj_layer _ hod, card_image_of_injective _ ht, card_univ, Fintype.card_fin]
            · rw [score_proj, sum_image (fun a _ b _ h => ht h)]
              exact hs
          obtain ⟨hr, he⟩ := repr_spec _ (mem_slice.mp hx).1 (mem_slice.mp hx).2.1
          have hor : Odd (univ.image (repr (proj (univ.image t)))).card := by
            rwa [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
          obtain ⟨σ, hσ⟩ := reindexC hr ht (proj_inj hor hod he)
          have h0 : Gy (repr (proj (univ.image t))) = 0 := congrFun hy ⟨_, hx⟩
          rw [hσ, Gyalt, h0, mul_zero]
        · exact sum_eq_zero fun K _ => by
            rw [show G K.1 t = 0 from by_contra fun h => hs (Ggr _ t h), mul_zero]
      · exact sum_eq_zero fun K _ => by
          rw [alt_noninj (Galt K.1) ht, mul_zero]
    funext K'
    have hK'c := (mem_reps.mp K'.2).1
    have hft : ft θ Gy (sortedTupleC w K'.1) = 0 := by
      have : Gy = 0 := funext hGy
      rw [this]
      simp [ft]
    have hexp : ft θ Gy (sortedTupleC w K'.1) =
        y K' * (((n+1 : ℕ) : ℂ) ^ w * Xi θ 0 K'.1 (sortedTupleC w K'.1)) := by
      simp only [Gy]
      rw [ft_sum]
      rw [sum_eq_single K']
      · rw [ft_smul, ft_ift hθ]
      · intro K _ hne
        rw [ft_smul, ft_ift hθ]
        have hz : Xi θ 0 K.1 (sortedTupleC w K'.1) = 0 := by
          apply Xi_eq_zero (mem_reps.mp K.2).1
          rintro d ⟨-, hd⟩
          rw [sorted_image hK'c] at hd
          exact hne (Subtype.ext (rep_unique (mem_reps.mp K.2).2 (mem_reps.mp K'.2).2 hd.symm))
        rw [hz, mul_zero, mul_zero]
      · simp
    rw [hexp] at hft
    have hm : ((n+1 : ℕ) : ℂ) ^ w ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hX := Xi_self_ne (θ := θ) ho hK'c
    rcases mul_eq_zero.mp hft with h0 | h0
    · exact h0
    · exact absurd h0 (mul_ne_zero hm hX)
  have hinj : Function.Injective enc := (injective_iff_map_eq_zero enc).mpr hker
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using hle

/-- Lemma 7.10: |slice a| + δ(a+1) ≤ |slice 0| for odd w. -/
theorem count_bound (ho : Odd w) (a : ℕ) :
    (slice n w a).card + ((reps (n+1) w).filter (fun K => Periodic K ∧ Compat K (a+1))).card ≤
      (slice n w 0).card := by
  have h1 := slice_le_compat (n := n) ho a
  have h2 := reps_le_slice0 (n := n) ho
  have hdisj : Disjoint ((reps (n+1) w).filter (fun K => Compat K a))
      ((reps (n+1) w).filter (fun K => Periodic K ∧ Compat K (a+1))) := by
    rw [disjoint_filter]
    rintro K _ hca ⟨hp, hcb⟩
    obtain ⟨d, hd, hfix⟩ := (periodic_iff K).mp hp
    have e1 := hca d hfix
    have e2 := hcb d hfix
    have e3 : (n+1) ∣ d.val := by
      have := Nat.dvd_sub e2 e1
      rwa [show (a + 1) * d.val - a * d.val = d.val by rw [add_mul, one_mul]; omega] at this
    exact hd (Fin.ext (by rw [Fin.val_zero]; exact Nat.eq_zero_of_dvd_of_lt e3 d.isLt))
  have hunion := card_union_of_disjoint hdisj
  have hsub : (reps (n+1) w).filter (fun K => Compat K a) ∪
      (reps (n+1) w).filter (fun K => Periodic K ∧ Compat K (a+1)) ⊆ reps (n+1) w :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have h3 := card_le_card hsub
  omega

end Words
end VT.Comp

#print axioms VT.Comp.count_bound
