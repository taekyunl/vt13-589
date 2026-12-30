import VTVanish
import VTMax
import VTReflect

/-! Theorem B. When n+1 is a prime power or a product of two distinct
primes, a single-deletion-correcting code that uses at most two cyclically
adjacent checksums in each odd layer of the circle picture is no larger
than VT_0(n).

The layer machinery (proj, Pred, layer, slice, layer_comparison,
slice_max) comes unchanged from the earlier files of the project.
The alternating lift below adapts an earlier version over ZMod p
to the complex numbers. The kernel argument is new: the Fourier transform
on (Z/m)^w diagonalises the sum of single particle shifts, and a vanishing
eigenvalue forces a translation symmetry (VTVanish) that is incompatible
with a fixed grade c not divisible by the relevant prime. -/
noncomputable section
namespace VT.Grade
open Finset Del VT VT.Cyclic

/-! ### Alternating lift over ℂ -/
section Alt
variable {m w : ℕ} [NeZero m]

/-- Move particle i one step forward. -/
def adv (t : Fin w → Fin m) (i : Fin w) : Fin w → Fin m :=
  fun j => if j = i then t j + 1 else t j

def sortedTupleC (w : ℕ) (s : Finset (Fin m)) : Fin w → Fin m :=
  if h : s.card = w then fun j => (s.orderIsoOfFin h j).val else fun _ => 0

def tupleMatrixC (t : Fin w → Fin m) : Matrix (Fin w) (Fin w) ℂ :=
  Matrix.of fun i j => if t i = sortedTupleC w (univ.image t) j then 1 else 0

def altC (F : Finset (Fin m) → ℂ) (t : Fin w → Fin m) : ℂ :=
  (tupleMatrixC t).det * F (univ.image t)

theorem reindexC {t u : Fin w → Fin m} (ht : Function.Injective t)
    (hu : Function.Injective u) (he : univ.image t = univ.image u) :
    ∃ σ : Equiv.Perm (Fin w), u = t ∘ σ := by
  have h : Set.range u = Set.range t := by
    simpa only [coe_image,coe_univ,Set.image_univ] using
      congrArg (fun s : Finset (Fin m) => (s : Set (Fin m))) he.symm
  let e := Equiv.ofInjective t ht
  let d := (Equiv.ofInjective u hu).trans (Equiv.setCongr h)
  refine ⟨d.trans e.symm, ?_⟩
  funext j
  change (d j).val = (e (e.symm (d j))).val
  rw [e.apply_symm_apply]

theorem altC_comp (F : Finset (Fin m) → ℂ) (t : Fin w → Fin m)
    (σ : Equiv.Perm (Fin w)) :
    altC F (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * altC F t := by
  have he : univ.image (t ∘ σ) = univ.image t := by
    rw [← image_image,image_univ_of_surjective σ.surjective]
  have hm : tupleMatrixC (t ∘ σ) = (tupleMatrixC t).submatrix σ id := by
    ext i j
    simp only [tupleMatrixC,Matrix.of_apply,Matrix.submatrix_apply,he,Function.comp_apply,id_eq]
  rw [altC,altC,he,hm,Matrix.det_permute,mul_assoc]

theorem altC_eq_zero (F : Finset (Fin m) → ℂ) {t : Fin w → Fin m}
    (h : F (univ.image t) = 0) : altC F t = 0 := by
  rw [altC,h,mul_zero]

theorem altC_collision (F : Finset (Fin m) → ℂ) {t : Fin w → Fin m}
    (ht : ¬ Function.Injective t) : altC F t = 0 := by
  obtain ⟨i,j,hij,hn⟩ := Function.not_injective_iff.mp ht
  have he : tupleMatrixC t i = tupleMatrixC t j := by
    funext k
    simp only [tupleMatrixC,Matrix.of_apply,hij]
  rw [altC,Matrix.det_zero_of_row_eq hn he,zero_mul]

theorem altC_ne_iff (F : Finset (Fin m) → ℂ) {t : Fin w → Fin m}
    (ht : Function.Injective t) : altC F t ≠ 0 ↔ F (univ.image t) ≠ 0 := by
  refine ⟨fun h h0 => h (altC_eq_zero _ h0),?_⟩
  intro h h0
  let s := univ.image t
  have hc : s.card = w := by unfold s; rw [card_image_of_injective _ ht]; simp
  let u := sortedTupleC w s
  have hu : Function.Injective u := by
    unfold u sortedTupleC
    rw [dif_pos hc]
    intro i j he
    exact (s.orderIsoOfFin hc).injective (Subtype.ext he)
  have he : univ.image u = s := by
    unfold u sortedTupleC
    rw [dif_pos hc]
    ext j
    constructor
    · intro hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact (s.orderIsoOfFin hc i).property
    · intro hj
      obtain ⟨i,hi⟩ := (s.orderIsoOfFin hc).surjective ⟨j,hj⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have hm : tupleMatrixC u = 1 := by
    ext i j
    simp only [tupleMatrixC,Matrix.of_apply,he,Matrix.one_apply]
    change (if u i = u j then _ else _) = _
    simp only [hu.eq_iff]
  obtain ⟨σ,hσ⟩ := reindexC ht hu he.symm
  have hv : altC F u = 0 := by rw [hσ,altC_comp,h0,mul_zero]
  rw [altC,hm,Matrix.det_one,one_mul,he] at hv
  exact h hv

theorem adv_comp (t : Fin w → Fin m) (σ : Equiv.Perm (Fin w)) (i : Fin w) :
    adv (t ∘ σ) i = adv t (σ i) ∘ σ := by
  funext j
  simp only [adv,Function.comp_apply,σ.injective.eq_iff]

theorem shiftC_comp (F : Finset (Fin m) → ℂ) (t : Fin w → Fin m)
    (σ : Equiv.Perm (Fin w)) :
    ∑ i, altC F (adv (t ∘ σ) i) = ((σ.sign : ℤ) : ℂ) * ∑ i, altC F (adv t i) := by
  simp_rw [adv_comp,altC_comp]
  rw [← mul_sum]
  exact congrArg (fun z : ℂ => ((σ.sign : ℤ) : ℂ) * z)
    (Equiv.sum_comp σ (fun i => altC F (adv t i)))

theorem shiftC_collision (F : Finset (Fin m) → ℂ) {t : Fin w → Fin m}
    (ht : ¬ Function.Injective t) : ∑ i, altC F (adv t i) = 0 := by
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp ht
  have he : t ∘ Equiv.swap a b = t := by
    funext i
    by_cases ha : i = a
    · subst i; simp [hab]
    by_cases hb : i = b
    · subst i; simp [hab]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ha hb]
  have hv := adv_comp t (Equiv.swap a b) b
  rw [he,Equiv.swap_apply_right] at hv
  rw [← sum_subset (subset_univ ({a,b} : Finset (Fin w))) ?_,sum_pair hne,
      hv,altC_comp,Equiv.Perm.sign_swap hne]
  · simp
  · intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    apply altC_collision
    exact Function.not_injective_iff.mpr ⟨a,b,by
      simp only [adv,if_neg (Ne.symm hi.1),if_neg (Ne.symm hi.2),hab],hne⟩

end Alt

/-! ### The kernel lemma -/
section Kernel
variable {m w : ℕ} [NeZero m]

/-- Fourier transform on (Fin m)^w. -/
def ft (θ : ℂ) (g : (Fin w → Fin m) → ℂ) (κ : Fin w → Fin m) : ℂ :=
  ∑ u, g u * ∏ j, θ ^ ((u j).val * (κ j).val)

def advEquiv (i : Fin w) : (Fin w → Fin m) ≃ (Fin w → Fin m) where
  toFun t := adv t i
  invFun u := fun j => if j = i then u j - 1 else u j
  left_inv t := by
    funext j
    by_cases h : j = i <;> simp [adv, h]
  right_inv u := by
    funext j
    by_cases h : j = i <;> simp [adv, h]

theorem adv_factor {θ : ℂ} (hθ : θ ^ m = 1) (t κ : Fin w → Fin m) (i : Fin w) :
    ∏ j, θ ^ ((adv t i j).val * (κ j).val) =
      θ ^ (κ i).val * ∏ j, θ ^ ((t j).val * (κ j).val) := by
  have e : ∀ j, θ ^ ((adv t i j).val * (κ j).val) =
      (if j = i then θ ^ (κ j).val else 1) * θ ^ ((t j).val * (κ j).val) := by
    intro j
    by_cases h : j = i
    · subst h
      have ha : adv t j j = t j + 1 := if_pos rfl
      rw [ha, if_pos rfl, ← pow_add]
      apply pow_congr hθ
      have h1 : ((1 : Fin m) : ℕ) ≡ 1 [MOD m] := by
        rw [Fin.val_one']
        exact Nat.mod_modEq 1 m
      calc ((t j + 1 : Fin m) : ℕ) * (κ j).val
          ≡ ((t j).val + ((1 : Fin m) : ℕ)) * (κ j).val [MOD m] := by
            rw [Fin.val_add]; exact Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
        _ ≡ ((t j).val + 1) * (κ j).val [MOD m] :=
            Nat.ModEq.mul_right _ (Nat.ModEq.add_left _ h1)
        _ = (κ j).val + (t j).val * (κ j).val := by ring
    · simp [adv, h]
  rw [prod_congr rfl (fun j _ => e j), prod_mul_distrib]
  simp

theorem ft_shift {θ : ℂ} (hθ : θ ^ m = 1) (g : (Fin w → Fin m) → ℂ)
    (κ : Fin w → Fin m) (i : Fin w) :
    θ ^ (κ i).val * ∑ t, g (adv t i) * ∏ j, θ ^ ((t j).val * (κ j).val) = ft θ g κ := by
  unfold ft
  rw [mul_sum]
  refine Eq.trans ?_ (Fintype.sum_equiv (advEquiv i)
    (fun t => g (adv t i) * ∏ j, θ ^ ((adv t i j).val * (κ j).val))
    (fun u => g u * ∏ j, θ ^ ((u j).val * (κ j).val)) (fun t => rfl))
  refine sum_congr rfl fun t _ => ?_
  rw [adv_factor hθ]
  ring

theorem ft_kill {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (g : (Fin w → Fin m) → ℂ)
    (hsh : ∀ t, ∑ i, g (adv t i) = 0) (κ : Fin w → Fin m) :
    ft θ g κ * ∑ i, (θ ^ (κ i).val)⁻¹ = 0 := by
  have hne : ∀ i, θ ^ (κ i).val ≠ 0 := fun i => pow_ne_zero _ (hθ.ne_zero (NeZero.ne m))
  have hA : ∀ i, ft θ g κ * (θ ^ (κ i).val)⁻¹ =
      ∑ t, g (adv t i) * ∏ j, θ ^ ((t j).val * (κ j).val) := by
    intro i
    rw [← ft_shift hθ.pow_eq_one g κ i, mul_comm (θ ^ _) _, mul_assoc, mul_inv_cancel₀ (hne i),
      mul_one]
  rw [mul_sum]
  simp_rw [hA]
  rw [sum_comm]
  simp_rw [← sum_mul, hsh, zero_mul, sum_const_zero]

def precompEquiv (π : Equiv.Perm (Fin w)) : (Fin w → Fin m) ≃ (Fin w → Fin m) where
  toFun v := v ∘ π
  invFun u := u ∘ π.symm
  left_inv v := by funext j; simp
  right_inv u := by funext j; simp

theorem ft_perm (θ : ℂ) (g : (Fin w → Fin m) → ℂ)
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    (κ : Fin w → Fin m) (π : Equiv.Perm (Fin w)) :
    ft θ g (κ ∘ π) = ((π.sign : ℤ) : ℂ) * ft θ g κ := by
  unfold ft
  rw [mul_sum]
  refine (Fintype.sum_equiv (precompEquiv π)
    (fun v => ((π.sign : ℤ) : ℂ) * (g v * ∏ j, θ ^ ((v j).val * (κ j).val)))
    (fun u => g u * ∏ j, θ ^ ((u j).val * ((κ ∘ π) j).val)) ?_).symm
  intro v
  simp only [precompEquiv, Equiv.coe_fn_mk, Function.comp_apply]
  rw [halt v π, mul_assoc]
  congr 2
  exact (Equiv.prod_comp π (fun j => θ ^ ((v j).val * (κ j).val))).symm

theorem ft_noninj (θ : ℂ) (g : (Fin w → Fin m) → ℂ)
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    {κ : Fin w → Fin m} (hκ : ¬ Function.Injective κ) : ft θ g κ = 0 := by
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hκ
  have he : κ ∘ Equiv.swap a b = κ := by
    funext i
    by_cases ha : i = a
    · subst i; simp [hab]
    by_cases hb : i = b
    · subst i; simp [hab]
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ha hb]
  have h := ft_perm θ g halt κ (Equiv.swap a b)
  rw [he, Equiv.Perm.sign_swap hne] at h
  have h2 : (2 : ℂ) * ft θ g κ = 0 := by
    push_cast at h
    linear_combination h
  simpa using h2

theorem ft_vanish_zero {θ : ℂ} (hθ : IsPrimitiveRoot θ m)
    (hsize : (∃ p e, p.Prime ∧ m = p ^ (e+1)) ∨ ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p * q)
    (ho : Odd w) {c : ℕ} (hc : ∀ r, r.Prime → r ∣ m → r ∣ w → ¬ r ∣ c)
    (g : (Fin w → Fin m) → ℂ)
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    (hgr : ∀ t, g t ≠ 0 → (∑ i, (t i).val) ≡ c [MOD m])
    {κ : Fin w → Fin m} (hκ : Function.Injective κ) (hv : ∑ i, (θ ^ (κ i).val)⁻¹ = 0) :
    ft θ g κ = 0 := by
  have hK : (univ.image κ).card = w := by
    rw [card_image_of_injective _ hκ, card_univ, Fintype.card_fin]
  have hsum : ∑ k ∈ univ.image κ, θ⁻¹ ^ k.val = 0 := by
    rw [sum_image (fun a _ b _ h => hκ h)]
    simpa [inv_pow] using hv
  obtain ⟨r, d, hr, hmr, hinv, hrK⟩ := vanish_shift hθ.inv hsize (univ.image κ) hsum
  rw [hK] at hrK
  have hrc := hc r hr ⟨d, hmr⟩ hrK
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exact absurd (by rw [hmr, h0, mul_zero]) (NeZero.ne m)
    · exact h0
  have hκ' : Function.Injective (fun j => κ j + fe m d) := fun a b h => hκ (add_right_cancel h)
  have himg : univ.image (fun j => κ j + fe m d) = univ.image κ := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact (hinv (κ j)).mp (mem_image_of_mem κ (mem_univ j))
    · rw [card_image_of_injective _ hκ', hK, card_univ, Fintype.card_fin]
  obtain ⟨π, hπ⟩ := reindexC hκ hκ' himg.symm
  have h1 : ft θ g (fun j => κ j + fe m d) = θ ^ (c * d) * ft θ g κ := by
    unfold ft
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : g u = 0
    · simp [hu]
    have hgu := hgr u hu
    have e : ∀ j, θ ^ ((u j).val * (κ j + fe m d).val) =
        θ ^ ((u j).val * (κ j).val) * θ ^ ((u j).val * d) := by
      intro j
      rw [← pow_add]
      apply pow_congr hθ.pow_eq_one
      rw [Fin.val_add, fe_val]
      calc (u j).val * (((κ j).val + d % m) % m)
          ≡ (u j).val * ((κ j).val + d % m) [MOD m] := Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
        _ ≡ (u j).val * ((κ j).val + d) [MOD m] :=
            Nat.ModEq.mul_left _ (Nat.ModEq.add_left _ (Nat.mod_modEq _ _))
        _ = (u j).val * (κ j).val + (u j).val * d := by ring
    have hp : ∏ j, θ ^ ((u j).val * d) = θ ^ (c * d) := by
      rw [prod_pow_eq_pow_sum]
      apply pow_congr hθ.pow_eq_one
      rw [← sum_mul]
      exact Nat.ModEq.mul_right d hgu
    rw [prod_congr rfl (fun j _ => e j), prod_mul_distrib, hp]
    ring
  have h2 : ft θ g (fun j => κ j + fe m d) = ((π.sign : ℤ) : ℂ) * ft θ g κ := by
    rw [hπ]
    exact ft_perm θ g halt κ π
  by_contra hne
  have hω : θ ^ (c * d) = ((π.sign : ℤ) : ℂ) := mul_right_cancel₀ hne (h1.symm.trans h2)
  rcases Int.units_eq_one_or π.sign with hs | hs
  · rw [hs] at hω
    simp only [Units.val_one, Int.cast_one] at hω
    have hdvd := (hθ.pow_eq_one_iff_dvd _).mp hω
    rw [hmr] at hdvd
    exact hrc (Nat.dvd_of_mul_dvd_mul_right hd hdvd)
  · rw [hs] at hω
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hω
    have hpow : ((-1 : ℂ)) ^ r = 1 := by
      rw [← hω, ← pow_mul, show c * d * r = c * m by rw [hmr]; ring, pow_mul',
        hθ.pow_eq_one, one_pow]
    have hev : Even r := (neg_one_pow_eq_one_iff_even (by norm_num)).mp hpow
    have h2r : r = 2 := (Nat.Prime.even_iff hr).mp hev
    subst h2r
    obtain ⟨k, hk⟩ := ho
    obtain ⟨l, hl⟩ := hrK
    omega

theorem ft_inj {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {g : (Fin w → Fin m) → ℂ}
    (h : ∀ κ, ft θ g κ = 0) : g = 0 := by
  funext v
  have o : ∀ a b : Fin m, ∑ k : Fin m, θ ^ (a.val * k.val) * (θ ^ (b.val * k.val))⁻¹ =
      if a = b then (m : ℂ) else 0 := by
    intro a b
    simp_rw [mul_comm a.val, mul_comm b.val]
    exact orth hθ a b
  have key : ∑ κ : Fin w → Fin m, ft θ g κ * ∏ j, (θ ^ ((v j).val * (κ j).val))⁻¹ =
      (m : ℂ) ^ w * g v := by
    have e : ∀ u : Fin w → Fin m, ∑ κ : Fin w → Fin m,
        g u * (∏ j, θ ^ ((u j).val * (κ j).val)) * ∏ j, (θ ^ ((v j).val * (κ j).val))⁻¹ =
        g u * ∏ j, (if u j = v j then (m : ℂ) else 0) := by
      intro u
      simp_rw [← o]
      rw [Fintype.prod_sum, mul_sum]
      refine sum_congr rfl fun κ _ => ?_
      rw [prod_mul_distrib, mul_assoc]
    calc ∑ κ : Fin w → Fin m, ft θ g κ * ∏ j, (θ ^ ((v j).val * (κ j).val))⁻¹
        = ∑ κ : Fin w → Fin m, ∑ u : Fin w → Fin m,
            g u * (∏ j, θ ^ ((u j).val * (κ j).val)) * ∏ j, (θ ^ ((v j).val * (κ j).val))⁻¹ := by
          refine sum_congr rfl fun κ _ => ?_
          rw [ft, sum_mul]
      _ = ∑ u : Fin w → Fin m, ∑ κ : Fin w → Fin m,
            g u * (∏ j, θ ^ ((u j).val * (κ j).val)) * ∏ j, (θ ^ ((v j).val * (κ j).val))⁻¹ :=
          sum_comm
      _ = ∑ u : Fin w → Fin m, g u * ∏ j, (if u j = v j then (m : ℂ) else 0) :=
          sum_congr rfl fun u _ => e u
      _ = (m : ℂ) ^ w * g v := ?_
    rw [sum_eq_single v]
    · rw [prod_congr rfl (fun j _ => if_pos rfl), prod_const, card_univ, Fintype.card_fin,
        mul_comm]
    · intro u _ huv
      obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := by
        by_contra hc
        push Not at hc
        exact huv (funext hc)
      rw [prod_eq_zero (mem_univ j) (by simp [hj]), mul_zero]
    · intro hv
      exact absurd (mem_univ v) hv
  have h0 : ∑ κ : Fin w → Fin m, ft θ g κ * ∏ j, (θ ^ ((v j).val * (κ j).val))⁻¹ = 0 := by
    simp [h]
  rw [h0] at key
  have hm : (m : ℂ) ^ w ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne m))
  simpa [hm] using key.symm

/-- Kernel lemma: an alternating function of w labelled particles on the
circle Z/m, supported on one grade c and killed by the sum of single
particle shifts, vanishes when no prime dividing m and w divides c. -/
theorem grade_zero {θ : ℂ} (hθ : IsPrimitiveRoot θ m)
    (hsize : (∃ p e, p.Prime ∧ m = p ^ (e+1)) ∨ ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p * q)
    (ho : Odd w) {c : ℕ} (hc : ∀ r, r.Prime → r ∣ m → r ∣ w → ¬ r ∣ c)
    (g : (Fin w → Fin m) → ℂ)
    (halt : ∀ t (σ : Equiv.Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    (hgr : ∀ t, g t ≠ 0 → (∑ i, (t i).val) ≡ c [MOD m])
    (hsh : ∀ t, ∑ i, g (adv t i) = 0) : g = 0 := by
  apply ft_inj hθ
  intro κ
  by_cases hκ : Function.Injective κ
  · rcases mul_eq_zero.mp (ft_kill hθ g hsh κ) with h | h
    · exact h
    · exact ft_vanish_zero hθ hsize ho hc g halt hgr hκ h
  · exact ft_noninj θ g halt hκ

end Kernel

/-! ### Hall inequality for one grade of one layer -/
section Hall
variable {n w : ℕ}

theorem tuple_exists' {x : Word} (hx : x.length = n) (hl : layer x = w) :
    ∃ t : Fin w → Fin (n+1), Function.Injective t ∧ proj (univ.image t) = x := by
  obtain ⟨s,ho,rfl⟩ := proj_surj x hx
  have h : s.card = w := (proj_layer s ho).symm.trans hl
  exact ⟨s.orderEmbOfFin h,(s.orderEmbOfFin h).injective,
    by rw [image_orderEmbOfFin_univ]⟩

theorem image_adv (t : Fin w → Fin (n+1)) (hi : Function.Injective t)
    (i : Fin w) : univ.image (adv t i) =
      insert (t i + 1) ((univ.image t).erase (t i)) := by
  have he : (univ.erase i).image (adv t i) = (univ.erase i).image t := by
    refine image_congr fun j hj => ?_
    simp [adv,(mem_erase.mp hj).1]
  have h := image_insert (adv t i) i (univ.erase i)
  rw [insert_erase (mem_univ i), he,image_erase hi] at h
  simpa [adv] using h

theorem adv_pred (hn : 0 < n) (ho : Odd w)
    (t : Fin w → Fin (n+1)) (hi : Function.Injective t)
    (i : Fin w) (ha : Function.Injective (adv t i)) :
    Pred n (proj (univ.image t)) (proj (univ.image (adv t i))) := by
  have h₁ : t i ∈ univ.image t := mem_image_of_mem t (mem_univ i)
  refine ⟨univ.image t, by rwa [card_image_of_injective _ hi,card_univ,Fintype.card_fin],
    rfl,t i,h₁,?_,congrArg proj (image_adv t hi i).symm⟩
  intro hs
  have hne : t i + 1 ≠ t i := fun h =>
    (show n+1 ≠ 1 by omega) (Fin.one_eq_zero_iff.mp
      (add_left_cancel (show t i + 1 = t i + 0 by simpa using h)))
  have hc := card_image_of_injective univ ha
  rw [image_adv t hi i,insert_eq_of_mem (mem_erase.mpr ⟨hne,hs⟩),
    card_erase_of_mem h₁,card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hc
  have hpos := i.isLt
  omega

def GradeHall (n w c : ℕ) : Prop :=
  ∀ S T : Finset Word, S ⊆ words Bool n → (∀ z ∈ S, layer z = w ∧ score z ≡ c [MOD n+1]) →
  (∀ x z, z ∈ S → Pred n x z → x ∈ T) → S.card ≤ T.card

theorem grade_hall (hn : 0 < n)
    (hsize : (∃ p e, p.Prime ∧ n+1 = p ^ (e+1)) ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n+1 = p * q)
    (ho : Odd w) {c : ℕ} (hc : ∀ r, r.Prime → r ∣ n+1 → r ∣ w → ¬ r ∣ c) :
    GradeHall n w c := by
  classical
  intro S T L hL H
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, IsPrimitiveRoot θ (n+1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)⟩
  have loc (x : Word) : ∃ t : Fin w → Fin (n+1), x.length = n → layer x = w →
      Function.Injective t ∧ proj (univ.image t) = x := by
    by_cases h : x.length = n ∧ layer x = w
    · obtain ⟨t,ht⟩ := tuple_exists' h.1 h.2
      exact ⟨t,fun _ _ => ht⟩
    exact ⟨fun _ => 0, fun he hl => False.elim (h ⟨he,hl⟩)⟩
  choose repr repr_spec using loc
  let coeffC : (S → ℂ) → Finset (Fin (n+1)) → ℂ :=
    fun f s => if h : proj s ∈ S then f ⟨proj s,h⟩ else 0
  have coeff_add (f g : S → ℂ) (s) : coeffC (f + g) s = coeffC f s + coeffC g s := by
    by_cases h : proj s ∈ S <;> simp [coeffC, h]
  have coeff_smul (a : ℂ) (f : S → ℂ) (s) : coeffC (a • f) s = a * coeffC f s := by
    by_cases h : proj s ∈ S <;> simp [coeffC, h]
  let enc : (S → ℂ) →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun f x => ∑ i, altC (coeffC f) (adv (repr x.val) i)
      map_add' := by
        intro f g
        funext x
        simp only [Pi.add_apply, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        simp only [altC, coeff_add, mul_add]
      map_smul' := by
        intro a f
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [altC, coeff_smul]
        ring }
  have hker : ∀ f, enc f = 0 → f = 0 := by
    intro f hf
    let F := coeffC f
    have hact (t : Fin w → Fin (n+1)) : ∑ i, altC F (adv t i) = 0 := by
      by_cases ht : Function.Injective t
      · have hod : Odd (univ.image t).card := by
          rwa [card_image_of_injective _ ht,card_univ,Fintype.card_fin]
        by_cases hx : proj (univ.image t) ∈ T
        · obtain ⟨hr,he⟩ := repr_spec _ (proj_length (univ.image t))
            (by rw [proj_layer _ hod,card_image_of_injective _ ht,card_univ,Fintype.card_fin])
          have hor : Odd (univ.image (repr (proj (univ.image t)))).card := by
            rwa [card_image_of_injective _ hr,card_univ,Fintype.card_fin]
          obtain ⟨σ, hσ⟩ := reindexC hr ht (proj_inj hor hod he)
          have h0 : ∑ i, altC F (adv (repr (proj (univ.image t))) i) = 0 :=
            congrFun hf ⟨_, hx⟩
          rw [hσ, shiftC_comp, h0, mul_zero]
        refine sum_eq_zero fun i _ => ?_
        by_cases ha : Function.Injective (adv t i)
        · have hz : proj (univ.image (adv t i)) ∉ S :=
            fun h => hx (H _ _ h (adv_pred hn ho t ht i ha))
          exact altC_eq_zero F (by simp [F, coeffC, hz])
        exact altC_collision F ha
      exact shiftC_collision F ht
    have hzero := grade_zero hθ hsize ho hc (altC F) (altC_comp F) ?_ hact
    · funext x
      obtain ⟨t,ht,he⟩ := tuple_exists' (mem_words.mp (L x.property)) (hL x.val x.property).1
      have hv : altC F t = 0 := congrFun hzero t
      have hz : F (univ.image t) = 0 := by
        by_contra hne
        exact (altC_ne_iff F ht).mpr hne hv
      have hmem : proj (univ.image t) ∈ S := he ▸ x.property
      simp only [F, coeffC, dif_pos hmem] at hz
      have hx : (⟨proj (univ.image t), hmem⟩ : S) = x := Subtype.ext he
      rw [hx] at hz
      simpa using hz
    · intro t hne
      by_cases ht : Function.Injective t
      · have hF : F (univ.image t) ≠ 0 := (altC_ne_iff F ht).mp hne
        have hmem : proj (univ.image t) ∈ S := by
          by_contra hn'
          exact hF (by simp [F, coeffC, hn'])
        have hs := (hL _ hmem).2
        rw [score_proj, sum_image (fun a _ b _ h => ht h)] at hs
        exact hs
      · exact absurd (altC_collision F ht) hne
  have hinj : Function.Injective enc := (injective_iff_map_eq_zero enc).mpr hker
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using hle

end Hall

/-! ### From the grade Hall inequality to the code bound -/
section Bound
variable {n : ℕ}

theorem slice_bound_up (hn : 0 < n) {w a : ℕ} (ho : Odd w) (H : GradeHall n w (a+1))
    {C : Finset Word} (L : C ⊆ words Bool n) (hc : Correct C)
    (ha : ∀ x ∈ C, layer x = w → score x ≡ a [MOD n+1] ∨ score x ≡ a+1 [MOD n+1]) :
    (C.filter fun x => layer x = w).card ≤ (slice n w 0).card := by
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
  have ht : (A \ B).card ≤ (B \ A).card := by
    refine H _ _ hsub hwt ?_
    intro x z hz hx
    obtain ⟨hl,hw,he,y,hy,hy'⟩ := pred_spec hn hx
    have hzC := (mem_filter.mp (mem_sdiff.mp hz).1).1
    have hb : x ∈ B := mem_slice.mpr ⟨hl,hw.trans (hwt z hz).1,
      Nat.ModEq.add_right_cancel' 1 (he.symm.trans (hwt z hz).2)⟩
    exact mem_sdiff.mpr ⟨hb,fun hA => (mem_sdiff.mp hz).2
      ((hc x (mem_filter.mp hA).1 z hzC y hy hy') ▸ hb)⟩
  refine le_trans (show A.card ≤ B.card from ?_) (slice_max n w a ho)
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm] at h₂
  omega

theorem ball_reverse {x y : Word} (h : y ∈ ball x) : y.reverse ∈ ball x.reverse := by
  obtain ⟨u, v, a, rfl, rfl⟩ := mem_ball.mp h
  exact mem_ball.mpr ⟨v.reverse, u.reverse, a, by simp, by simp⟩

theorem layer_reverse (x : Word) : layer x.reverse = layer x := by
  simp [layer, VT.Level.wt_reverse]

/-- Reversal maps checksum a to -a and keeps layers, so the case where the
upper checksum is the bad one reduces to the previous bound. -/
theorem slice_bound_down (hn : 0 < n) {w a : ℕ} (ho : Odd w)
    (H : GradeHall n w (n * (a+1) + 1))
    {C : Finset Word} (L : C ⊆ words Bool n) (hc : Correct C)
    (ha : ∀ x ∈ C, layer x = w → score x ≡ a [MOD n+1] ∨ score x ≡ a+1 [MOD n+1]) :
    (C.filter fun x => layer x = w).card ≤ (slice n w 0).card := by
  let C' := C.image List.reverse
  have L' : C' ⊆ words Bool n := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    simpa using L hz
  have hc' : Correct C' := by
    intro x hx z hz y hy hy'
    obtain ⟨x0, hx0, rfl⟩ := mem_image.mp hx
    obtain ⟨z0, hz0, rfl⟩ := mem_image.mp hz
    have e := hc x0 hx0 z0 hz0 y.reverse (by simpa using ball_reverse hy)
      (by simpa using ball_reverse hy')
    rw [e]
  have ha' : ∀ x ∈ C', layer x = w →
      score x ≡ n * (a+1) [MOD n+1] ∨ score x ≡ n * (a+1) + 1 [MOD n+1] := by
    intro x hx hl
    obtain ⟨x0, hx0, rfl⟩ := mem_image.mp hx
    rw [layer_reverse] at hl
    have hlen : x0.length = n := mem_words.mp (L hx0)
    have hr := VT.Level.score_reverse x0
    rw [hlen] at hr
    have h1 : score x0.reverse + score x0 ≡ 0 [MOD n+1] := by
      rw [hr]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    rcases ha x0 hx0 hl with hs | hs
    · right
      have h2 : (n * (a+1) + 1) + a ≡ 0 [MOD n+1] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨a+1, by ring⟩
      exact Nat.ModEq.add_right_cancel' a
        ((Nat.ModEq.add_left _ hs.symm).trans (h1.trans h2.symm))
    · left
      have h2 : n * (a+1) + (a+1) ≡ 0 [MOD n+1] :=
        Nat.modEq_zero_iff_dvd.mpr ⟨a+1, by ring⟩
      exact Nat.ModEq.add_right_cancel' (a+1)
        ((Nat.ModEq.add_left _ hs.symm).trans (h1.trans h2.symm))
  have hb := slice_bound_up hn ho H L' hc' ha'
  have hfil : (C'.filter fun x => layer x = w) =
      (C.filter fun x => layer x = w).image List.reverse := by
    ext x
    simp only [C', mem_filter, mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hl⟩
      exact ⟨z, ⟨hz, by rwa [layer_reverse] at hl⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hl⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by rwa [layer_reverse]⟩
  rw [hfil, card_image_of_injective _ List.reverse_injective] at hb
  exact hb

theorem unique_prime {w r s : ℕ}
    (hsize : (∃ p e, p.Prime ∧ n+1 = p ^ (e+1)) ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n+1 = p * q)
    (ho : Odd w) (hw : w < n+1) (hs : s.Prime) (hsm : s ∣ n+1) (hsw : s ∣ w)
    (hr : r.Prime) (hrm : r ∣ n+1) (hrw : r ∣ w) : s = r := by
  rcases hsize with ⟨p, e, hp, hm⟩ | ⟨p, q, hp, hq, hpq, hm⟩
  · rw [hm] at hsm hrm
    have h1 := (Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow hsm)
    have h2 := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrm)
    rw [h1, h2]
  · rw [hm] at hsm hrm
    by_contra hne
    have hsr : s * r ∣ w := ((Nat.coprime_primes hs hr).mpr hne).mul_dvd_of_dvd_of_dvd hsw hrw
    have hs' : s = p ∨ s = q := by
      rcases (Nat.Prime.dvd_mul hs).mp hsm with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hp).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hs hq).mp h)
    have hr' : r = p ∨ r = q := by
      rcases (Nat.Prime.dvd_mul hr).mp hrm with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)
    have hprod : s * r = n + 1 := by
      rcases hs' with rfl | rfl <;> rcases hr' with rfl | rfl
      · exact absurd rfl hne
      · exact hm.symm
      · rw [mul_comm]; exact hm.symm
      · exact absurd rfl hne
    rw [hprod] at hsr
    have := Nat.le_of_dvd ho.pos hsr
    omega

theorem layer_bound (hn : 0 < n)
    (hsize : (∃ p e, p.Prime ∧ n+1 = p ^ (e+1)) ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n+1 = p * q)
    {w : ℕ} (ho : Odd w) (hw : w < n+1) {C : Finset Word} (L : C ⊆ words Bool n)
    (hc : Correct C) (h : Adjacent n w C) :
    (C.filter fun x => layer x = w).card ≤ (slice n w 0).card := by
  obtain ⟨a, ha⟩ := h
  by_cases hA : ∀ r, r.Prime → r ∣ n+1 → r ∣ w → ¬ r ∣ (a+1)
  · exact slice_bound_up hn ho (grade_hall hn hsize ho hA) L hc ha
  push Not at hA
  obtain ⟨r, hr, hrm, hrw, hra⟩ := hA
  refine slice_bound_down hn ho (grade_hall hn hsize ho ?_) L hc ha
  intro s hs hsm hsw hsc
  have hsa : s ∣ a := by
    have h1 : s ∣ (n+1) * (a+1) := dvd_mul_of_dvd_left hsm _
    rw [show (n+1) * (a+1) = (n * (a+1) + 1) + a by ring] at h1
    exact (Nat.dvd_add_right hsc).mp h1
  have hsr : s = r := unique_prime hsize ho hw hs hsm hsw hr hrm hrw
  subst hsr
  exact hs.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hsa).mp hra))

/-- An earlier top_slice, copied: the top layer of an odd circle
is the single word of all ones, whose checksum is zero. -/
theorem top_slice' (ho : Odd (n+1)) {C : Finset Word} (L : C ⊆ words Bool n) :
    (C.filter fun x => layer x = n+1).card ≤ (slice n (n+1) 0).card := by
  refine card_le_card fun x hx => ?_
  obtain ⟨h,hl⟩ := mem_filter.mp hx
  obtain ⟨s,hs,rfl⟩ := proj_surj x (mem_words.mp (L h))
  refine mem_slice.mpr ⟨proj_length _,hl,?_⟩
  have hu : s = univ :=
    eq_univ_of_card _ (by rw [Fintype.card_fin, ← proj_layer s hs, hl])
  rw [hu,score_proj,Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id]
  obtain ⟨a,ha⟩ := ho
  have he : (n+1) * (n+1-1) / 2 = a * (n+1) := by
    have : n+1-1 = a*2 := by omega
    rw [this,← mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 2),mul_comm]
  rw [he]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)

/-- Theorem B. -/
theorem two_class_bound (hn : 0 < n)
    (hsize : (∃ p e, p.Prime ∧ n+1 = p ^ (e+1)) ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n+1 = p * q)
    {C : Finset Word} (L : C ⊆ words Bool n) (hc : Correct C)
    (h : ∀ w ≤ n+1, Odd w → Adjacent n w C) : C.card ≤ (zero n).card := by
  refine layer_comparison L fun w hw ho => ?_
  rcases hw.eq_or_lt with he | ht
  · subst w
    exact top_slice' ho L
  · exact layer_bound hn hsize ho ht L hc (h w hw ho)

/-- Corollary: a code inside two adjacent VT classes. -/
theorem adjacent_classes_bound (hn : 0 < n)
    (hsize : (∃ p e, p.Prime ∧ n+1 = p ^ (e+1)) ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n+1 = p * q)
    {C : Finset Word} (L : C ⊆ words Bool n) (hc : Correct C) (a : ℕ)
    (hC : ∀ x ∈ C, score x ≡ a [MOD n+1] ∨ score x ≡ a+1 [MOD n+1]) :
    C.card ≤ (zero n).card :=
  two_class_bound hn hsize L hc (fun _ _ _ => ⟨a, fun x hx _ => hC x hx⟩)

end Bound
end VT.Grade

#print axioms VT.Grade.grade_zero
#print axioms VT.Grade.grade_hall
#print axioms VT.Grade.two_class_bound
#print axioms VT.Grade.adjacent_classes_bound
