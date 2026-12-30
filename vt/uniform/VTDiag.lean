import VTEps

/-! Matrix entries of the weighted operators on the Fourier side
(Lemma 7.6 and Lemma 7.7 of the paper, tuple form).
The entry bw1 / bw2 is the coefficient of the value at the representative K
in the equation at the representative K'. Between two different vanishing
representatives it is zero by the exchange lemma. On the diagonal of a
vanishing aperiodic representative it is a polynomial in the power sums
μ_K, and (P2) or (P3) makes one of these diagonal values nonzero. -/
noncomputable section
namespace VT.Comp
open Finset VT.Grade Equiv Fin.CommRing

variable {m w : ℕ} [NeZero m] {θ : ℂ}

/-! ### Characters of Fin m and power sums of a listing -/

def ee (θ : ℂ) (a : Fin m) : ℂ := θ ^ a.val

theorem ee_add (hθ : θ ^ m = 1) (a b : Fin m) : ee θ (a + b) = ee θ a * ee θ b := by
  unfold ee
  rw [← pow_add]
  apply pow_congr hθ
  rw [Fin.val_add]
  exact Nat.mod_modEq _ _

theorem ee_neg (hθ : θ ^ m = 1) (a : Fin m) : ee θ (-a) = (ee θ a)⁻¹ := by
  have := pow_neg_val hθ 1 a
  simpa [ee] using this

theorem ee_mul (hθ : θ ^ m = 1) (r ℓ : Fin m) : θ ^ (r.val * ℓ.val) = ee θ (r * ℓ) := by
  unfold ee
  rw [Fin.val_mul]
  exact pow_congr hθ (Nat.mod_modEq _ _).symm

theorem ee_conj (hθ : IsPrimitiveRoot θ m) (a : Fin m) :
    (starRingEnd ℂ) (ee θ a) = ee θ (-a) := by
  rw [ee_neg hθ.pow_eq_one]
  exact conj_root hθ a.val

/-- The power sum of a listing: Σ_i θ^{a κ_i}. -/
def MM (θ : ℂ) (κ : Fin w → Fin m) (a : Fin m) : ℂ := ∑ i, ee θ (a * κ i)

theorem MM_neg (hθ : IsPrimitiveRoot θ m) (κ : Fin w → Fin m) (a : Fin m) :
    MM θ κ (-a) = (starRingEnd ℂ) (MM θ κ a) := by
  unfold MM
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ee_conj hθ, neg_mul]

theorem MM_neg_eq_zero (hθ : IsPrimitiveRoot θ m) (κ : Fin w → Fin m) (a : Fin m) :
    MM θ κ (-a) = 0 ↔ MM θ κ a = 0 := by
  rw [MM_neg hθ, map_eq_zero]

theorem sum_sorted {β : Type*} [AddCommMonoid β] {K : Finset (Fin m)} (hK : K.card = w)
    (f : Fin m → β) : ∑ i, f (sortedTupleC w K i) = ∑ k ∈ K, f k := by
  have h := sum_image (f := f) (s := (univ : Finset (Fin w))) (g := sortedTupleC w K)
    (fun a _ b _ hab => sorted_inj hK hab)
  rw [sorted_image hK] at h
  exact h.symm

theorem MM_fe (hθ : θ ^ m = 1) {K : Finset (Fin m)} (hK : K.card = w) (j : ℕ) :
    MM θ (sortedTupleC w K) (fe m j) = mu θ K j := by
  unfold MM mu
  rw [← sum_sorted hK (fun k => θ ^ (j * k.val))]
  refine sum_congr rfl fun i _ => ?_
  unfold ee
  rw [Fin.val_mul, fe_val]
  apply pow_congr hθ
  exact (Nat.mod_modEq _ _).trans (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _))

theorem fe_one : fe m 1 = 1 := Fin.ext rfl

theorem MM_one (hθ : θ ^ m = 1) {K : Finset (Fin m)} (hK : K.card = w) :
    MM θ (sortedTupleC w K) 1 = mu θ K 1 := by
  rw [← fe_one, MM_fe hθ hK]

theorem sum2_ee (hθ : θ ^ m = 1) (κ : Fin w → Fin m) (a b : Fin m) :
    ∑ i, ∑ j, ee θ (a * κ i + b * κ j) = MM θ κ a * MM θ κ b := by
  unfold MM
  rw [sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ee_add hθ]

theorem sum3_ee (hθ : θ ^ m = 1) (κ : Fin w → Fin m) (a b c : Fin m) :
    ∑ i, ∑ j, ∑ k, ee θ (a * κ i + b * κ j + c * κ k) = MM θ κ a * MM θ κ b * MM θ κ c := by
  unfold MM
  rw [sum_mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [ee_add hθ, ee_add hθ]

/-! ### The exchange lemma applied to a bump -/

theorem mu_tl (hθ : θ ^ m = 1) (K : Finset (Fin m)) (d : Fin m) :
    mu θ (tl K d) 1 = θ ^ d.val * mu θ K 1 := by
  unfold mu tl
  rw [sum_image (fun a _ b _ h => add_right_cancel h), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have := pow_val_add hθ k d 1
  simp only [one_mul, mul_one] at this ⊢
  rw [this, mul_comm]

/-- A bump of a vanishing listing whose image is a vanishing set gives back
the same set. -/
theorem bump_eq (hθ : IsPrimitiveRoot θ m) {K L : Finset (Fin m)} (hK : K.card = w)
    (hvK : mu θ K 1 = 0) (hvL : mu θ L 1 = 0) {η : Fin w → Fin m}
    (hsupp : (univ.filter fun b => η b ≠ 0).card ≤ 3) (hsum : ∑ b, η b = 0)
    (hinj : Function.Injective (sortedTupleC w K + η))
    (himg : univ.image (sortedTupleC w K + η) = L) : L = K := by
  have hκK : ∀ b, sortedTupleC w K b ∈ K := fun b => by
    have := mem_image_of_mem (sortedTupleC w K) (mem_univ b)
    rwa [sorted_image hK] at this
  have hLc : L.card = K.card := by rw [← himg, image_card hinj, hK]
  refine exchange_sets hθ hLc ?_ hvL hvK ?_
  · calc (L \ K).card ≤ ((univ.filter fun b => η b ≠ 0).image (sortedTupleC w K + η)).card := by
          apply card_le_card
          intro x hx
          rw [mem_sdiff, ← himg] at hx
          obtain ⟨b, -, rfl⟩ := mem_image.mp hx.1
          refine mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, fun h0 => hx.2 ?_⟩, rfl⟩
          rw [Pi.add_apply, h0, add_zero]
          exact hκK b
      _ ≤ (univ.filter fun b => η b ≠ 0).card := card_image_le
      _ ≤ 3 := hsupp
  · have e1 : ∑ x ∈ L, x.val = ∑ b, ((sortedTupleC w K + η) b).val := by
      rw [← himg, sum_image (fun a _ b _ h => hinj h)]
    have e2 : ∑ x ∈ K, x.val = ∑ b, (sortedTupleC w K b).val :=
      (sum_sorted hK (fun x : Fin m => x.val)).symm
    have e3 : ∑ b, (sortedTupleC w K + η) b = ∑ b, sortedTupleC w K b := by
      simp only [Pi.add_apply, sum_add_distrib, hsum, add_zero]
    rw [e1, e2]
    refine (val_sum_modEq univ (sortedTupleC w K + η)).symm.trans ?_
    rw [e3]
    exact val_sum_modEq univ _

theorem Xi_off (hθ : IsPrimitiveRoot θ m) {c : ℕ} {K K' : Finset (Fin m)}
    (hK : K ∈ reps m w) (hK' : K' ∈ reps m w) (hne : K ≠ K')
    (hv : mu θ K 1 = 0) (hv' : mu θ K' 1 = 0) {η : Fin w → Fin m}
    (hsupp : (univ.filter fun b => η b ≠ 0).card ≤ 3) (hsum : ∑ b, η b = 0) :
    Xi θ c K (sortedTupleC w K' + η) = 0 := by
  apply Xi_eq_zero (mem_reps.mp hK).1
  rintro d ⟨hinj, himg⟩
  have hvd : mu θ (tl K d) 1 = 0 := by rw [mu_tl hθ.pow_eq_one, hv, mul_zero]
  have h1 := bump_eq hθ (mem_reps.mp hK').1 hv' hvd hsupp hsum hinj himg
  exact hne (rep_unique (mem_reps.mp hK).2 (mem_reps.mp hK').2 h1)

theorem Xi_diag (hθ : IsPrimitiveRoot θ m) {c : ℕ} {K : Finset (Fin m)} (hK : K.card = w)
    (hap : ¬ Periodic K) (hv : mu θ K 1 = 0) {η : Fin w → Fin m}
    (hsupp : (univ.filter fun b => η b ≠ 0).card ≤ 3) (hsum : ∑ b, η b = 0) :
    Xi θ c K (sortedTupleC w K + η) = eps (sortedTupleC w K) (sortedTupleC w K + η) := by
  unfold Xi eps
  rw [sum_eq_single (0 : Fin m)]
  · refine sum_congr rfl fun σ _ => ?_
    by_cases h : sortedTupleC w K + η = sortedTupleC w K ∘ σ
    · rw [if_pos (by rw [h]; funext j; simp), if_pos h]
      simp
    · rw [if_neg (fun h' => h (by rw [h']; funext j; simp)), if_neg h]
  · intro d _ hd
    refine sum_eq_zero fun σ _ => ?_
    rw [if_neg]
    intro he
    have hinj : Function.Injective (sortedTupleC w K + η) := by
      rw [he]
      intro a b hab
      exact σ.injective (sorted_inj hK (add_right_cancel hab))
    have himg : univ.image (sortedTupleC w K + η) = tl K d := by rw [he, image_shift_perm hK]
    have hvd : mu θ (tl K d) 1 = 0 := by rw [mu_tl hθ.pow_eq_one, hv, mul_zero]
    have h1 := bump_eq hθ hK hv hvd hsupp hsum hinj himg
    exact hap ((periodic_iff K).mpr ⟨d, hd, h1⟩)
  · simp

/-! ### The matrix entries -/

/-- Coefficient of the value at K in the equation at K', one-site weight. -/
def bw1 (w : ℕ) (θ : ℂ) (c : ℕ) (r : Fin m) (K' K : Finset (Fin m)) : ℂ :=
  ∑ i : Fin w, ∑ j : Fin w, ∑ ℓ : Fin m,
    ((if j ≠ i then 1 else 0) * (m : ℂ)⁻¹ * (θ ^ (r.val * ℓ.val))⁻¹) *
      ((θ ^ ((sortedTupleC w K' + eta1 i j ℓ) i).val)⁻¹ *
        Xi θ c K (sortedTupleC w K' + eta1 i j ℓ))

/-- Coefficient of the value at K in the equation at K', two-site weight. -/
def bw2 (w : ℕ) (θ : ℂ) (c : ℕ) (r₂ r₃ : Fin m) (K' K : Finset (Fin m)) : ℂ :=
  ∑ i : Fin w, ∑ j : Fin w, ∑ k : Fin w, ∑ ℓ₁ : Fin m, ∑ ℓ₂ : Fin m,
    ((if j ≠ i ∧ k ≠ i ∧ j ≠ k then 1 else 0) * ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) *
      ((θ ^ (r₂.val * ℓ₁.val))⁻¹ * (θ ^ (r₃.val * ℓ₂.val))⁻¹)) *
      ((θ ^ ((sortedTupleC w K' + eta2 i j k ℓ₁ ℓ₂) i).val)⁻¹ *
        Xi θ c K (sortedTupleC w K' + eta2 i j k ℓ₁ ℓ₂))

theorem bw1_off (hθ : IsPrimitiveRoot θ m) {c : ℕ} {K K' : Finset (Fin m)}
    (hK : K ∈ reps m w) (hK' : K' ∈ reps m w) (hne : K ≠ K')
    (hv : mu θ K 1 = 0) (hv' : mu θ K' 1 = 0) (r : Fin m) : bw1 w θ c r K' K = 0 := by
  unfold bw1
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun ℓ _ => ?_
  rw [Xi_off hθ hK hK' hne hv hv' (supp_eta1 i j ℓ) (sum_eta1 i j ℓ), mul_zero, mul_zero]

theorem bw2_off (hθ : IsPrimitiveRoot θ m) {c : ℕ} {K K' : Finset (Fin m)}
    (hK : K ∈ reps m w) (hK' : K' ∈ reps m w) (hne : K ≠ K')
    (hv : mu θ K 1 = 0) (hv' : mu θ K' 1 = 0) (r₂ r₃ : Fin m) : bw2 w θ c r₂ r₃ K' K = 0 := by
  unfold bw2
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ =>
    sum_eq_zero fun ℓ₁ _ => sum_eq_zero fun ℓ₂ _ => ?_
  rw [Xi_off hθ hK hK' hne hv hv' (supp_eta2 i j k ℓ₁ ℓ₂) (sum_eta2 i j k ℓ₁ ℓ₂), mul_zero,
    mul_zero]

/-! ### Diagonal values -/

def T1 (θ : ℂ) (κ : Fin w → Fin m) (r : Fin m) (i j : Fin w) : ℂ :=
  ee θ (-1 * κ i + 0 * κ j) - ee θ (-r * κ i + (r - 1) * κ j)

def T2 (θ : ℂ) (κ : Fin w → Fin m) (r₂ r₃ : Fin m) (i j k : Fin w) : ℂ :=
  ee θ (-1 * κ i + 0 * κ j + 0 * κ k) - ee θ (-1 * κ i + (r₂ - r₃) * κ j + (r₃ - r₂) * κ k)
    - ee θ (-r₂ * κ i + (r₂ - 1) * κ j + 0 * κ k) - ee θ (-r₃ * κ i + 0 * κ j + (r₃ - 1) * κ k)
    + ee θ (-r₃ * κ i + (r₂ - 1) * κ j + (r₃ - r₂) * κ k)
    + ee θ (-r₂ * κ i + (r₂ - r₃) * κ j + (r₃ - 1) * κ k)

def D1 (θ : ℂ) (κ : Fin w → Fin m) (r : Fin m) : ℂ :=
  MM θ κ (-1) * MM θ κ 0 - MM θ κ (-r) * MM θ κ (r - 1)

def D2 (θ : ℂ) (κ : Fin w → Fin m) (r₂ r₃ : Fin m) : ℂ :=
  MM θ κ (-1) * MM θ κ 0 * MM θ κ 0 - MM θ κ (-1) * MM θ κ (r₂ - r₃) * MM θ κ (r₃ - r₂)
    - MM θ κ (-r₂) * MM θ κ (r₂ - 1) * MM θ κ 0 - MM θ κ (-r₃) * MM θ κ 0 * MM θ κ (r₃ - 1)
    + MM θ κ (-r₃) * MM θ κ (r₂ - 1) * MM θ κ (r₃ - r₂)
    + MM θ κ (-r₂) * MM θ κ (r₂ - r₃) * MM θ κ (r₃ - 1)

theorem T1_same (κ : Fin w → Fin m) (r : Fin m) (i : Fin w) : T1 θ κ r i i = 0 := by
  unfold T1
  have h : (-r * κ i + (r - 1) * κ i : Fin m) = -1 * κ i + 0 * κ i := by ring
  rw [h, sub_self]

theorem T2_ij (κ : Fin w → Fin m) (r₂ r₃ : Fin m) (i k : Fin w) : T2 θ κ r₂ r₃ i i k = 0 := by
  unfold T2
  have h3 : (-r₂ * κ i + (r₂ - 1) * κ i + 0 * κ k : Fin m) = -1 * κ i + 0 * κ i + 0 * κ k := by
    ring
  have h5 : (-r₃ * κ i + (r₂ - 1) * κ i + (r₃ - r₂) * κ k : Fin m) =
      -1 * κ i + (r₂ - r₃) * κ i + (r₃ - r₂) * κ k := by ring
  have h6 : (-r₂ * κ i + (r₂ - r₃) * κ i + (r₃ - 1) * κ k : Fin m) =
      -r₃ * κ i + 0 * κ i + (r₃ - 1) * κ k := by ring
  rw [h3, h5, h6]
  ring

theorem T2_ik (κ : Fin w → Fin m) (r₂ r₃ : Fin m) (i j : Fin w) : T2 θ κ r₂ r₃ i j i = 0 := by
  unfold T2
  have h4 : (-r₃ * κ i + 0 * κ j + (r₃ - 1) * κ i : Fin m) = -1 * κ i + 0 * κ j + 0 * κ i := by
    ring
  have h6 : (-r₂ * κ i + (r₂ - r₃) * κ j + (r₃ - 1) * κ i : Fin m) =
      -1 * κ i + (r₂ - r₃) * κ j + (r₃ - r₂) * κ i := by ring
  have h5 : (-r₃ * κ i + (r₂ - 1) * κ j + (r₃ - r₂) * κ i : Fin m) =
      -r₂ * κ i + (r₂ - 1) * κ j + 0 * κ i := by ring
  rw [h4, h6, h5]
  ring

theorem T2_jk (κ : Fin w → Fin m) (r₂ r₃ : Fin m) (i j : Fin w) : T2 θ κ r₂ r₃ i j j = 0 := by
  unfold T2
  have h2 : (-1 * κ i + (r₂ - r₃) * κ j + (r₃ - r₂) * κ j : Fin m) =
      -1 * κ i + 0 * κ j + 0 * κ j := by ring
  have h6 : (-r₂ * κ i + (r₂ - r₃) * κ j + (r₃ - 1) * κ j : Fin m) =
      -r₂ * κ i + (r₂ - 1) * κ j + 0 * κ j := by ring
  have h5 : (-r₃ * κ i + (r₂ - 1) * κ j + (r₃ - r₂) * κ j : Fin m) =
      -r₃ * κ i + 0 * κ j + (r₃ - 1) * κ j := by ring
  rw [h2, h6, h5]
  ring

theorem sum_T1 (hθ : θ ^ m = 1) (κ : Fin w → Fin m) (r : Fin m) :
    ∑ i, ∑ j, T1 θ κ r i j = D1 θ κ r := by
  unfold T1 D1
  simp only [sum_sub_distrib, sum2_ee hθ]

theorem sum_T2 (hθ : θ ^ m = 1) (κ : Fin w → Fin m) (r₂ r₃ : Fin m) :
    ∑ i, ∑ j, ∑ k, T2 θ κ r₂ r₃ i j k = D2 θ κ r₂ r₃ := by
  unfold T2 D2
  simp only [sum_add_distrib, sum_sub_distrib, sum3_ee hθ]

theorem bw1_diag (hθ : IsPrimitiveRoot θ m) {c : ℕ} {K : Finset (Fin m)} (hK : K.card = w)
    (hap : ¬ Periodic K) (hv : mu θ K 1 = 0) (r : Fin m) :
    bw1 w θ c r K K = (m : ℂ)⁻¹ * D1 θ (sortedTupleC w K) r := by
  have hθ1 := hθ.pow_eq_one
  have hκ : Function.Injective (sortedTupleC w K) := sorted_inj hK
  have hX : ∀ η : Fin w → Fin m, (univ.filter fun b => η b ≠ 0).card ≤ 3 → ∑ b, η b = 0 →
      Xi θ c K (sortedTupleC w K + η) = eps (sortedTupleC w K) (sortedTupleC w K + η) :=
    fun η h1 h2 => Xi_diag hθ hK hap hv h1 h2
  rw [← sum_T1 hθ1, mul_sum]
  unfold bw1
  set κ := sortedTupleC w K with hκdef
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [T1_same, mul_zero]
    exact sum_eq_zero fun ℓ _ => by simp
  · have hji : j ≠ i := Ne.symm hij
    have e : ∀ ℓ : Fin m, ((if j ≠ i then 1 else 0) * (m : ℂ)⁻¹ * (θ ^ (r.val * ℓ.val))⁻¹) *
        ((θ ^ ((κ + eta1 i j ℓ) i).val)⁻¹ * Xi θ c K (κ + eta1 i j ℓ)) =
        ((m : ℂ)⁻¹ * ee θ (-(r * ℓ) + -(κ i + -ℓ))) * eps κ (κ + eta1 i j ℓ) := by
      intro ℓ
      rw [if_pos hji, hX _ (supp_eta1 i j ℓ) (sum_eta1 i j ℓ), Pi.add_apply, eta1_i hij,
        ee_add hθ1, ee_neg hθ1, ee_neg hθ1, ← ee_mul hθ1]
      unfold ee
      ring
    have hA : (-(r * 0) + -(κ i + -0) : Fin m) = -1 * κ i + 0 * κ j := by ring
    have hB : (-(r * (κ i - κ j)) + -(κ i + -(κ i - κ j)) : Fin m) =
        -r * κ i + (r - 1) * κ j := by ring
    rw [sum_congr rfl fun ℓ _ => e ℓ, eps_sum1 hκ hij]
    beta_reduce
    rw [hA, hB, T1, mul_sub]

theorem bw2_diag (hθ : IsPrimitiveRoot θ m) {c : ℕ} {K : Finset (Fin m)} (hK : K.card = w)
    (hap : ¬ Periodic K) (hv : mu θ K 1 = 0) (r₂ r₃ : Fin m) :
    bw2 w θ c r₂ r₃ K K = ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) * D2 θ (sortedTupleC w K) r₂ r₃ := by
  have hθ1 := hθ.pow_eq_one
  have hκ : Function.Injective (sortedTupleC w K) := sorted_inj hK
  have hX : ∀ η : Fin w → Fin m, (univ.filter fun b => η b ≠ 0).card ≤ 3 → ∑ b, η b = 0 →
      Xi θ c K (sortedTupleC w K + η) = eps (sortedTupleC w K) (sortedTupleC w K + η) :=
    fun η h1 h2 => Xi_diag hθ hK hap hv h1 h2
  rw [← sum_T2 hθ1, mul_sum]
  unfold bw2
  set κ := sortedTupleC w K with hκdef
  set q : ℂ := (m : ℂ)⁻¹ * (m : ℂ)⁻¹ with hq
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hd : j ≠ i ∧ k ≠ i ∧ j ≠ k
  · obtain ⟨hji, hki, hjk⟩ := hd
    have hij := hji.symm
    have hik := hki.symm
    have e : ∀ ℓ₁ ℓ₂ : Fin m, ((if j ≠ i ∧ k ≠ i ∧ j ≠ k then 1 else 0) * q *
        ((θ ^ (r₂.val * ℓ₁.val))⁻¹ * (θ ^ (r₃.val * ℓ₂.val))⁻¹)) *
        ((θ ^ ((κ + eta2 i j k ℓ₁ ℓ₂) i).val)⁻¹ * Xi θ c K (κ + eta2 i j k ℓ₁ ℓ₂)) =
        (q * ee θ (-(r₂ * ℓ₁) + -(r₃ * ℓ₂) + -(κ i + -(ℓ₁ + ℓ₂)))) *
          eps κ (κ + eta2 i j k ℓ₁ ℓ₂) := by
      intro ℓ₁ ℓ₂
      rw [if_pos ⟨hji, hki, hjk⟩, hX _ (supp_eta2 i j k ℓ₁ ℓ₂) (sum_eta2 i j k ℓ₁ ℓ₂),
        Pi.add_apply, eta2_i hij hik, ee_add hθ1, ee_add hθ1, ee_neg hθ1, ee_neg hθ1,
        ee_neg hθ1, ← ee_mul hθ1, ← ee_mul hθ1]
      unfold ee
      ring
    rw [sum_congr rfl fun ℓ₁ _ => sum_congr rfl fun ℓ₂ _ => e ℓ₁ ℓ₂, eps_sum2 hκ hij hik hjk]
    beta_reduce
    have a1 : (-(r₂ * 0) + -(r₃ * 0) + -(κ i + -(0 + 0)) : Fin m) =
        -1 * κ i + 0 * κ j + 0 * κ k := by ring
    have a2 : (-(r₂ * (κ k - κ j)) + -(r₃ * (κ j - κ k)) + -(κ i + -(κ k - κ j + (κ j - κ k))) :
        Fin m) = -1 * κ i + (r₂ - r₃) * κ j + (r₃ - r₂) * κ k := by ring
    have a3 : (-(r₂ * (κ i - κ j)) + -(r₃ * 0) + -(κ i + -(κ i - κ j + 0)) : Fin m) =
        -r₂ * κ i + (r₂ - 1) * κ j + 0 * κ k := by ring
    have a4 : (-(r₂ * 0) + -(r₃ * (κ i - κ k)) + -(κ i + -(0 + (κ i - κ k))) : Fin m) =
        -r₃ * κ i + 0 * κ j + (r₃ - 1) * κ k := by ring
    have a5 : (-(r₂ * (κ k - κ j)) + -(r₃ * (κ i - κ k)) + -(κ i + -(κ k - κ j + (κ i - κ k))) :
        Fin m) = -r₃ * κ i + (r₂ - 1) * κ j + (r₃ - r₂) * κ k := by ring
    have a6 : (-(r₂ * (κ i - κ j)) + -(r₃ * (κ j - κ k)) + -(κ i + -(κ i - κ j + (κ j - κ k))) :
        Fin m) = -r₂ * κ i + (r₂ - r₃) * κ j + (r₃ - 1) * κ k := by ring
    rw [a1, a2, a3, a4, a5, a6, T2]
    ring
  · rw [sum_eq_zero fun ℓ₁ _ => sum_eq_zero fun ℓ₂ _ => by rw [if_neg hd]; ring]
    push Not at hd
    by_cases hji : j = i
    · subst hji
      rw [T2_ij, mul_zero]
    by_cases hki : k = i
    · subst hki
      rw [T2_ik, mul_zero]
    · rw [hd hji hki, T2_jk, mul_zero]

/-! ### A nonzero diagonal value -/

theorem diag_alg (hθ : IsPrimitiveRoot θ m) (κ : Fin w → Fin m) (hv : MM θ κ 1 = 0)
    (h3 : ∃ A B : Fin m, MM θ κ A * MM θ κ B * MM θ κ (A + B + 1) ≠ 0) :
    (∃ r : Fin m, D1 θ κ r ≠ 0) ∨ (∃ r₂ r₃ : Fin m, D2 θ κ r₂ r₃ ≠ 0) := by
  have hMm1 : MM θ κ (-1) = 0 := (MM_neg_eq_zero hθ κ 1).mpr hv
  by_cases hP2 : ∃ a : Fin m, MM θ κ a * MM θ κ (a + 1) ≠ 0
  · obtain ⟨a, ha⟩ := hP2
    left
    refine ⟨a + 1, ?_⟩
    have e : a + 1 - 1 = a := by ring
    rw [D1, hMm1, zero_mul, zero_sub, neg_ne_zero, e]
    refine mul_ne_zero ?_ (left_ne_zero_of_mul ha)
    rw [Ne, MM_neg_eq_zero hθ]
    exact right_ne_zero_of_mul ha
  · push Not at hP2
    obtain ⟨A, B, hj⟩ := h3
    have hA : MM θ κ A ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hj)
    have hB : MM θ κ B ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj)
    have hC : MM θ κ (A + B + 1) ≠ 0 := right_ne_zero_of_mul hj
    have hA1 : MM θ κ (A + 1) = 0 := (mul_eq_zero.mp (hP2 A)).resolve_left hA
    have hAB : MM θ κ (A + B) = 0 := (mul_eq_zero.mp (hP2 (A + B))).resolve_right hC
    right
    refine ⟨-A, -A - B, ?_⟩
    have e1 : -(-A) = A := neg_neg A
    have e2 : -A - 1 = -(A + 1) := by ring
    have e3 : -(-A - B) = A + B := by ring
    have e4 : -A - B - 1 = -(A + B + 1) := by ring
    have e5 : -A - (-A - B) = B := by ring
    rw [D2, e1, e2, e3, e4, e5, hMm1, MM_neg hθ κ (A + 1), hA1, hAB, MM_neg hθ κ (A + B + 1)]
    have hC' : (starRingEnd ℂ) (MM θ κ (A + B + 1)) ≠ 0 := by rwa [Ne, map_eq_zero]
    convert mul_ne_zero (mul_ne_zero hA hB) hC' using 1
    simp only [map_zero]
    ring

/-- Lemma 7.7: under (P3) some diagonal entry of a vanishing aperiodic
representative is nonzero. -/
theorem diag_exists (hθ : IsPrimitiveRoot θ m) {c : ℕ} {K : Finset (Fin m)} (hK : K.card = w)
    (hap : ¬ Periodic K) (hv : mu θ K 1 = 0)
    (h3 : ∃ j₁ j₂ : ℕ, mu θ K j₁ * mu θ K j₂ * mu θ K (j₁ + j₂ + 1) ≠ 0) :
    (∃ r : Fin m, bw1 w θ c r K K ≠ 0) ∨ (∃ r₂ r₃ : Fin m, bw2 w θ c r₂ r₃ K K ≠ 0) := by
  have hθ1 := hθ.pow_eq_one
  have hm : (m : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m))
  have hv' : MM θ (sortedTupleC w K) 1 = 0 := by rw [MM_one hθ1 hK, hv]
  have h3' : ∃ A B : Fin m, MM θ (sortedTupleC w K) A * MM θ (sortedTupleC w K) B *
      MM θ (sortedTupleC w K) (A + B + 1) ≠ 0 := by
    obtain ⟨j₁, j₂, hj⟩ := h3
    refine ⟨fe m j₁, fe m j₂, ?_⟩
    rw [← fe_one, ← fe_add, ← fe_add, MM_fe hθ1 hK, MM_fe hθ1 hK, MM_fe hθ1 hK]
    exact hj
  rcases diag_alg hθ _ hv' h3' with ⟨r, hr⟩ | ⟨r₂, r₃, hr⟩
  · left
    exact ⟨r, by rw [bw1_diag hθ hK hap hv]; exact mul_ne_zero hm hr⟩
  · right
    exact ⟨r₂, r₃, by rw [bw2_diag hθ hK hap hv]; exact mul_ne_zero (mul_ne_zero hm hm) hr⟩

end VT.Comp

#print axioms VT.Comp.bw1_off
#print axioms VT.Comp.bw2_off
#print axioms VT.Comp.diag_exists
