import VTExchange
import VTGrade

/-! Orbits of w-subsets of Z/m under translation, a set of orbit
representatives, and the behaviour of the Fourier transform of an
alternating graded function along an orbit (Lemmas 7.1 and 7.2 of the
paper, in tuple form). -/
noncomputable section
namespace VT.Comp
open Finset VT.Grade

variable {m w : ℕ} [NeZero m]

/-! ### Translates -/

def tl (K : Finset (Fin m)) (d : Fin m) : Finset (Fin m) := K.image (· + d)

theorem mem_tl {K : Finset (Fin m)} {d k : Fin m} : k ∈ tl K d ↔ k - d ∈ K := by
  unfold tl
  constructor
  · intro hk
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    simpa using hx
  · intro h
    exact mem_image.mpr ⟨k - d, h, by simp⟩

theorem tl_zero (K : Finset (Fin m)) : tl K 0 = K := by
  ext k; simp [mem_tl]

theorem tl_tl (K : Finset (Fin m)) (d e : Fin m) : tl (tl K d) e = tl K (d + e) := by
  ext k; simp only [mem_tl]; rw [sub_sub, add_comm e d]

theorem card_tl (K : Finset (Fin m)) (d : Fin m) : (tl K d).card = K.card :=
  card_image_of_injective _ (add_left_injective d)

theorem tl_eq_iff (K : Finset (Fin m)) (d : Fin m) :
    tl K d = K ↔ ∀ k, k ∈ K ↔ k + d ∈ K := by
  constructor
  · intro h k
    constructor
    · intro hk
      have : k + d ∈ tl K d := mem_tl.mpr (by simpa using hk)
      rwa [h] at this
    · intro hk
      have : k + d ∈ tl K d := by rw [h]; exact hk
      simpa using mem_tl.mp this
  · intro h
    ext k
    rw [mem_tl, h (k - d), sub_add_cancel]

theorem periodic_iff (K : Finset (Fin m)) : Periodic K ↔ ∃ d : Fin m, d ≠ 0 ∧ tl K d = K := by
  unfold Periodic
  simp only [tl_eq_iff]

theorem tl_image (κ : Fin w → Fin m) (d : Fin m) :
    tl (univ.image κ) d = univ.image (fun j => κ j + d) := by
  unfold tl; rw [image_image]; rfl

/-! ### Orbit representatives -/

def IsRep (K : Finset (Fin m)) : Prop := ∀ d : Fin m, toColex K ≤ toColex (tl K d)

instance : DecidablePred (IsRep (m := m)) := fun K =>
  inferInstanceAs (Decidable (∀ d : Fin m, toColex K ≤ toColex (tl K d)))

def reps (m w : ℕ) [NeZero m] : Finset (Finset (Fin m)) :=
  (powersetCard w (univ : Finset (Fin m))).filter IsRep

theorem mem_reps {K : Finset (Fin m)} : K ∈ reps m w ↔ K.card = w ∧ IsRep K := by
  simp [reps, mem_powersetCard]

theorem rep_exists (K : Finset (Fin m)) : ∃ d : Fin m, IsRep (tl K d) := by
  obtain ⟨d, -, hd⟩ := exists_min_image (univ : Finset (Fin m)) (fun d => toColex (tl K d))
    univ_nonempty
  refine ⟨d, fun e => ?_⟩
  rw [tl_tl]
  exact hd (d + e) (mem_univ _)

theorem rep_unique {K K' : Finset (Fin m)} (h : IsRep K) (h' : IsRep K') {d : Fin m}
    (hd : tl K d = K') : K = K' := by
  have h1 : toColex K ≤ toColex K' := hd ▸ h d
  have hK : tl K' (-d) = K := by rw [← hd, tl_tl, add_neg_cancel, tl_zero]
  have h2 : toColex K' ≤ toColex K := hK ▸ h' (-d)
  exact toColex_inj.mp (le_antisymm h1 h2)

theorem orbit_rep {K : Finset (Fin m)} (hK : K.card = w) :
    ∃ K₀ ∈ reps m w, ∃ d : Fin m, K = tl K₀ d := by
  obtain ⟨d, hd⟩ := rep_exists K
  refine ⟨tl K d, mem_reps.mpr ⟨by rw [card_tl, hK], hd⟩, -d, ?_⟩
  rw [tl_tl, add_neg_cancel, tl_zero]

/-! ### Sorted listing of a set -/

theorem sorted_inj {K : Finset (Fin m)} (hK : K.card = w) :
    Function.Injective (sortedTupleC w K) := by
  unfold sortedTupleC
  rw [dif_pos hK]
  intro i j he
  exact (K.orderIsoOfFin hK).injective (Subtype.ext he)

theorem sorted_image {K : Finset (Fin m)} (hK : K.card = w) :
    univ.image (sortedTupleC w K) = K := by
  unfold sortedTupleC
  rw [dif_pos hK]
  ext j
  constructor
  · intro hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact (K.orderIsoOfFin hK i).property
  · intro hj
    obtain ⟨i, hi⟩ := (K.orderIsoOfFin hK).surjective ⟨j, hj⟩
    exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

theorem image_card {κ : Fin w → Fin m} (hκ : Function.Injective κ) :
    (univ.image κ).card = w := by
  rw [card_image_of_injective _ hκ, card_univ, Fintype.card_fin]

theorem comp_inj {κ : Fin w → Fin m} (hκ : Function.Injective κ) {σ τ : Equiv.Perm (Fin w)}
    (h : κ ∘ σ = κ ∘ τ) : σ = τ :=
  Equiv.ext fun j => hκ (congrFun h j)

/-! ### Arithmetic in Fin m -/

theorem nsmul_val (n : ℕ) (d : Fin m) : (n • d).val = (n * d.val) % m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod, add_mul, one_mul]

theorem val_sum_modEq {ι : Type*} (s : Finset ι) (f : ι → Fin m) :
    (∑ i ∈ s, f i).val ≡ ∑ i ∈ s, (f i).val [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Fin.val_add]
    exact (Nat.mod_modEq _ _).trans (Nat.ModEq.add_left _ ih)

theorem iter_shift {κ : Fin w → Fin m} {d : Fin m} {σ : Equiv.Perm (Fin w)}
    (hσ : (fun j => κ j + d) = κ ∘ σ) (n : ℕ) :
    (fun j => κ j + n • d) = κ ∘ ⇑(σ ^ n) := by
  induction n with
  | zero => funext j; simp
  | succ n ih =>
    funext j
    have h1 := congrFun ih j
    simp only [Function.comp_apply] at h1
    rw [succ_nsmul, ← add_assoc, h1, pow_succ']
    show κ ((σ ^ n) j) + d = κ (σ ((σ ^ n) j))
    exact congrFun hσ ((σ ^ n) j)

theorem tl_nsmul {K : Finset (Fin m)} {d : Fin m} (h : tl K d = K) (n : ℕ) : tl K (n • d) = K := by
  induction n with
  | zero => simpa using tl_zero K
  | succ n ih => rw [succ_nsmul, ← tl_tl, ih, h]

/-- The permutation induced on an odd orbit listing by a stabilising
translation is even. -/
theorem sign_stab (ho : Odd w) {κ : Fin w → Fin m} (hκ : Function.Injective κ) {d : Fin m}
    (hd : tl (univ.image κ) d = univ.image κ) {σ : Equiv.Perm (Fin w)}
    (hσ : (fun j => κ j + d) = κ ∘ σ) : σ.sign = 1 := by
  by_cases d0 : d = 0
  · subst d0
    have : σ = 1 := comp_inj hκ (by rw [← hσ]; funext j; simp)
    rw [this, Equiv.Perm.sign_one]
  set K := univ.image κ
  have hdpos : 0 < d.val := Nat.pos_of_ne_zero (fun h => d0 (Fin.ext h))
  set g := Nat.gcd d.val m with hg
  have hgm : g ∣ m := Nat.gcd_dvd_right _ _
  have hgd : g ∣ d.val := Nat.gcd_dvd_left _ _
  have hglt : g < m := lt_of_le_of_lt (Nat.le_of_dvd hdpos hgd) d.isLt
  obtain ⟨x, -, hx⟩ := Nat.exists_mul_mod_eq_gcd hglt
  set d' : Fin m := x • d
  have hd'v : d'.val = g := by rw [nsmul_val, mul_comm]; exact hx
  have hKd' : tl K d' = K := tl_nsmul hd x
  set r := m / g
  have hmr : m = r * g := (Nat.div_mul_cancel hgm).symm
  have hrw : r ∣ w := by
    have hfe : fe m g = d' := Fin.ext (by rw [fe_val, hd'v]; exact Nat.mod_eq_of_lt hglt)
    have := card_dvd_of_shift hmr K (by rw [hfe]; exact (tl_eq_iff K d').mp hKd')
    rwa [image_card hκ] at this
  have hro : Odd r := Odd.of_dvd_nat ho hrw
  have hκ' : Function.Injective (fun j => κ j + d') := fun a b h => hκ (add_right_cancel h)
  obtain ⟨σ', hσ'⟩ := reindexC hκ hκ' (by rw [← tl_image]; exact hKd'.symm)
  have hrd : r • d' = 0 := by
    apply Fin.ext
    rw [nsmul_val, hd'v, ← hmr, Nat.mod_self]
    rfl
  have hpow : σ' ^ r = 1 := by
    have := iter_shift hσ' r
    rw [hrd] at this
    exact (comp_inj hκ (by rw [← this]; funext j; simp)).symm
  have hs' : σ'.sign = 1 := by
    have h1 : Equiv.Perm.sign (σ' ^ r) = 1 := by rw [hpow, map_one]
    rw [map_pow] at h1
    rcases Int.units_eq_one_or σ'.sign with h | h
    · exact h
    · exfalso
      have h2 := congrArg (fun u : ℤˣ => (u : ℤ)) h1
      norm_num [h, Units.val_pow_eq_pow_val, hro.neg_one_pow] at h2
  set q := d.val / g
  have hqd : q • d' = d := by
    apply Fin.ext
    rw [nsmul_val, hd'v, Nat.div_mul_cancel hgd]
    exact Nat.mod_eq_of_lt d.isLt
  have hσq : σ = σ' ^ q := by
    have := iter_shift hσ' q
    rw [hqd] at this
    exact comp_inj hκ (by rw [← hσ, this])
  rw [hσq, map_pow, hs', one_pow]

/-! ### Fourier transform along an orbit -/

def Compat (K : Finset (Fin m)) (c : ℕ) : Prop := ∀ d : Fin m, tl K d = K → m ∣ c * d.val

variable {θ : ℂ}

theorem ft_translate (hθ : IsPrimitiveRoot θ m) {c : ℕ} (g : (Fin w → Fin m) → ℂ)
    (hgr : ∀ t, g t ≠ 0 → (∑ i, (t i).val) ≡ c [MOD m]) (κ : Fin w → Fin m) (d : Fin m) :
    ft θ g (fun j => κ j + d) = θ ^ (c * d.val) * ft θ g κ := by
  unfold ft
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : g u = 0
  · simp [hu]
  have hgu := hgr u hu
  have e : ∀ j, θ ^ ((u j).val * (κ j + d).val) =
      θ ^ ((u j).val * (κ j).val) * θ ^ ((u j).val * d.val) := by
    intro j
    rw [← pow_add]
    apply pow_congr hθ.pow_eq_one
    rw [Fin.val_add]
    calc (u j).val * (((κ j).val + d.val) % m)
        ≡ (u j).val * ((κ j).val + d.val) [MOD m] := Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
      _ = (u j).val * (κ j).val + (u j).val * d.val := by ring
  have hp : ∏ j, θ ^ ((u j).val * d.val) = θ ^ (c * d.val) := by
    rw [prod_pow_eq_pow_sum]
    apply pow_congr hθ.pow_eq_one
    rw [← sum_mul]
    exact Nat.ModEq.mul_right _ hgu
  rw [prod_congr rfl (fun j _ => e j), prod_mul_distrib, hp]
  ring

theorem ft_rep_noncompat (hθ : IsPrimitiveRoot θ m) (ho : Odd w) {c : ℕ}
    (g : (Fin w → Fin m) → ℂ)
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    (hgr : ∀ t, g t ≠ 0 → (∑ i, (t i).val) ≡ c [MOD m])
    {K : Finset (Fin m)} (hK : K.card = w) (hnc : ¬ Compat K c) :
    ft θ g (sortedTupleC w K) = 0 := by
  unfold Compat at hnc
  push Not at hnc
  obtain ⟨d, hd, hnd⟩ := hnc
  set κ := sortedTupleC w K
  have hκ := sorted_inj hK
  have him := sorted_image hK
  have hκ' : Function.Injective (fun j => κ j + d) := fun a b h => hκ (add_right_cancel h)
  obtain ⟨σ, hσ⟩ := reindexC hκ hκ' (by rw [← tl_image, him, hd])
  have hs : σ.sign = 1 := sign_stab ho hκ (by rw [him, hd]) hσ
  have h1 := ft_translate hθ g hgr κ d
  rw [hσ, ft_perm θ g halt κ σ, hs] at h1
  simp only [Units.val_one, Int.cast_one, one_mul] at h1
  have hne : θ ^ (c * d.val) ≠ 1 := by
    intro h
    exact hnd ((hθ.pow_eq_one_iff_dvd _).mp h)
  have : (1 - θ ^ (c * d.val)) * ft θ g κ = 0 := by linear_combination h1
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

theorem ft_orbit (hθ : IsPrimitiveRoot θ m) {c : ℕ} (g : (Fin w → Fin m) → ℂ)
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    (hgr : ∀ t, g t ≠ 0 → (∑ i, (t i).val) ≡ c [MOD m])
    {K : Finset (Fin m)} (hK : K.card = w) {κ : Fin w → Fin m} (hκ : Function.Injective κ)
    {d : Fin m} (he : univ.image κ = tl K d) :
    ∃ σ : Equiv.Perm (Fin w), κ = (fun j => sortedTupleC w K (σ j) + d) ∧
      ft θ g κ = ((σ.sign : ℤ) : ℂ) * θ ^ (c * d.val) * ft θ g (sortedTupleC w K) := by
  set v := fun j => sortedTupleC w K j + d
  have hv : Function.Injective v := fun a b h => sorted_inj hK (add_right_cancel h)
  have hiv : univ.image v = tl K d := by rw [← tl_image, sorted_image hK]
  obtain ⟨σ, hσ⟩ := reindexC hv hκ (by rw [hiv, he])
  refine ⟨σ, hσ, ?_⟩
  rw [hσ, ft_perm θ g halt v σ, ft_translate hθ g hgr]
  ring

theorem image_shift_perm {K : Finset (Fin m)} (hK : K.card = w) (σ : Equiv.Perm (Fin w))
    (d : Fin m) : univ.image (fun j => sortedTupleC w K (σ j) + d) = tl K d := by
  calc univ.image (fun j => sortedTupleC w K (σ j) + d)
      = (univ.image σ).image (fun j => sortedTupleC w K j + d) := by rw [image_image]; rfl
    _ = univ.image (fun j => sortedTupleC w K j + d) := by
        rw [image_univ_of_surjective σ.surjective]
    _ = tl K d := by rw [← tl_image, sorted_image hK]

/-- The orbit function of a representative: the signed phases of the
listings of all translates. -/
def Xi (θ : ℂ) (c : ℕ) (K : Finset (Fin m)) (κ : Fin w → Fin m) : ℂ :=
  ∑ d : Fin m, ∑ σ : Equiv.Perm (Fin w),
    if κ = (fun j => sortedTupleC w K (σ j) + d) then ((σ.sign : ℤ) : ℂ) * θ ^ (c * d.val) else 0

theorem Xi_eq_zero {c : ℕ} {K : Finset (Fin m)} (hK : K.card = w) {κ : Fin w → Fin m}
    (h : ∀ d : Fin m, ¬ (Function.Injective κ ∧ univ.image κ = tl K d)) : Xi θ c K κ = 0 := by
  unfold Xi
  refine sum_eq_zero fun d _ => sum_eq_zero fun σ _ => ?_
  rw [if_neg]
  intro he
  apply h d
  refine ⟨?_, ?_⟩
  · rw [he]
    intro a b hab
    exact σ.injective (sorted_inj hK (add_right_cancel hab))
  · rw [he, image_shift_perm hK]

theorem Xi_eq {c : ℕ} {K : Finset (Fin m)} (hK : K.card = w) (hap : ¬ Periodic K)
    {d₀ : Fin m} {σ₀ : Equiv.Perm (Fin w)} :
    Xi θ c K (fun j => sortedTupleC w K (σ₀ j) + d₀) =
      ((σ₀.sign : ℤ) : ℂ) * θ ^ (c * d₀.val) := by
  unfold Xi
  have hκ := sorted_inj hK
  rw [sum_eq_single d₀]
  · rw [sum_eq_single σ₀]
    · rw [if_pos rfl]
    · intro σ _ hσ
      rw [if_neg]
      intro he
      apply hσ
      apply (comp_inj hκ _).symm
      funext j
      exact add_right_cancel (congrFun he j)
    · simp
  · intro d _ hd
    refine sum_eq_zero fun σ _ => ?_
    rw [if_neg]
    intro he
    apply hd
    -- the images give tl K d₀ = tl K d, so K is fixed by d₀ - d
    have himg : tl K d₀ = tl K d := by
      rw [← image_shift_perm hK σ₀ d₀, ← image_shift_perm hK σ d, he]
    have hfix : tl K (d₀ - d) = K := by
      have := congrArg (fun L => tl L (-d)) himg
      simp only [tl_tl, add_neg_cancel, tl_zero] at this
      rw [sub_eq_add_neg]; exact this
    by_contra hne
    exact hap ((periodic_iff K).mpr ⟨d₀ - d, sub_ne_zero.mpr (Ne.symm hne), hfix⟩)
  · simp

/-- Expansion of the Fourier transform of an alternating graded function
over the aperiodic orbits, when it vanishes at the periodic
representatives. -/
theorem ft_expand (hθ : IsPrimitiveRoot θ m) {c : ℕ} (g : (Fin w → Fin m) → ℂ)
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    (hgr : ∀ t, g t ≠ 0 → (∑ i, (t i).val) ≡ c [MOD m])
    (hper : ∀ K ∈ reps m w, Periodic K → ft θ g (sortedTupleC w K) = 0)
    (κ : Fin w → Fin m) [DecidablePred (Periodic (m := m))] :
    ft θ g κ = ∑ K ∈ (reps m w).filter (fun K => ¬ Periodic K),
      Xi θ c K κ * ft θ g (sortedTupleC w K) := by
  by_cases hκ : Function.Injective κ
  · obtain ⟨K₀, hK₀, d₀, he⟩ := orbit_rep (image_card hκ)
    have hK₀c := (mem_reps.mp hK₀).1
    obtain ⟨σ₀, hσ₀, hft⟩ := ft_orbit hθ g halt hgr hK₀c hκ he
    -- every other representative contributes zero
    have hother : ∀ K ∈ (reps m w).filter (fun K => ¬ Periodic K), K ≠ K₀ → Xi θ c K κ = 0 := by
      intro K hK hne
      have hKc := (mem_reps.mp (mem_filter.mp hK).1).1
      apply Xi_eq_zero hKc
      rintro d ⟨-, hd⟩
      apply hne
      have : tl K d = tl K₀ d₀ := by rw [← hd, he]
      have h2 : tl K (d - d₀) = K₀ := by
        have := congrArg (fun L => tl L (-d₀)) this
        simp only [tl_tl, add_neg_cancel, tl_zero] at this
        rw [sub_eq_add_neg]; exact this
      exact rep_unique (mem_reps.mp (mem_filter.mp hK).1).2 (mem_reps.mp hK₀).2 h2
    by_cases hp : Periodic K₀
    · rw [hft, hper K₀ hK₀ hp, mul_zero]
      refine (sum_eq_zero fun K hK => ?_).symm
      rw [hother K hK (fun h => (mem_filter.mp hK).2 (h ▸ hp)), zero_mul]
    · have hmem : K₀ ∈ (reps m w).filter (fun K => ¬ Periodic K) := mem_filter.mpr ⟨hK₀, hp⟩
      rw [sum_eq_single K₀ (fun K hK hne => by rw [hother K hK hne, zero_mul])
        (fun h => absurd hmem h), hft, hσ₀, Xi_eq hK₀c hp]
  · rw [ft_noninj θ g halt hκ]
    refine (sum_eq_zero fun K hK => ?_).symm
    rw [Xi_eq_zero (mem_reps.mp (mem_filter.mp hK).1).1 (fun d h => hκ h.1), zero_mul]

/-- The Fourier transform of an alternating graded function vanishes once
it vanishes at every representative. -/
theorem ft_zero_of_reps (hθ : IsPrimitiveRoot θ m) {c : ℕ} (g : (Fin w → Fin m) → ℂ)
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    (hgr : ∀ t, g t ≠ 0 → (∑ i, (t i).val) ≡ c [MOD m])
    (h : ∀ K ∈ reps m w, ft θ g (sortedTupleC w K) = 0) : g = 0 := by
  apply ft_inj hθ
  intro κ
  by_cases hκ : Function.Injective κ
  · obtain ⟨K₀, hK₀, d₀, he⟩ := orbit_rep (image_card hκ)
    obtain ⟨σ₀, -, hft⟩ := ft_orbit hθ g halt hgr (mem_reps.mp hK₀).1 hκ he
    rw [hft, h K₀ hK₀, mul_zero]
  · exact ft_noninj θ g halt hκ

end VT.Comp

#print axioms VT.Comp.sign_stab
#print axioms VT.Comp.ft_expand
