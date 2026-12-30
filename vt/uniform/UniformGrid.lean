import VTGapDefs

/-!
# Sparse Fourier support forces weight separation

Take a nonzero complex function on a cyclic group of odd order. Suppose every
frequency in its Fourier support is divisible by at least k primes in S, where
S is a set of distinct prime divisors of the group order. On any coset of the
subgroup of order ∏ p ∈ S, p where the function does not vanish identically,
at least 3^k entries are nonzero.

We remove one p at a time. If three particular slices all contain a nonzero
point, the claim follows by induction at k - 1 on each. Otherwise a difference
of two slices is nonzero. Its Fourier transform vanishes at every multiple of
p, so induction applies at k. This also treats prime powers in the group order.
-/

noncomputable section
namespace VT.Uniform
open Finset VT.Grade

variable {w : ℕ} [NeZero w]

/-- Support in the coset through x of the kernel of multiplication by L. -/
def gridSupport (f : Fin w → ℂ) (x : Fin w) (L : ℕ) : Finset (Fin w) :=
  univ.filter fun y => f y ≠ 0 ∧ L * y.val ≡ L * x.val [MOD w]

omit [NeZero w] in
private theorem mem_grid {f : Fin w → ℂ} {x y : Fin w} {L : ℕ} :
    y ∈ gridSupport f x L ↔ f y ≠ 0 ∧ L * y.val ≡ L * x.val [MOD w] := by
  simp [gridSupport]

private theorem shift_mod (x : Fin w) (u L : ℕ) :
    L * (x + fe w u).val ≡ L * x.val + L * u [MOD w] := by
  rw [Fin.val_add, fe_val, ← Nat.mul_add]
  exact Nat.ModEq.mul_left _ ((Nat.mod_modEq _ _).trans
    (Nat.ModEq.add_left _ (Nat.mod_modEq _ _)))

private theorem shift_mod_big {p d : ℕ} (h : w = p * d) (x : Fin w) (L i : ℕ) :
    (p * L) * (x + fe w (i * d)).val ≡ (p * L) * x.val [MOD w] := by
  have hd : (p * L) * (i * d) ≡ 0 [MOD w] := by
    exact Nat.modEq_zero_iff_dvd.mpr ⟨L * i, by rw [h]; ring⟩
  exact (shift_mod x _ _).trans ((Nat.ModEq.add_left _ hd).trans (by rw [Nat.add_zero]))

private theorem lift_mod {x y : Fin w} {p d : ℕ} (h : w = p * d) (L i : ℕ)
    (hy : L * y.val ≡ L * (x + fe w (i * d)).val [MOD w]) :
    (p * L) * y.val ≡ (p * L) * x.val [MOD w] := by
  have hy' := Nat.ModEq.mul_left p hy
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hy'
  exact hy'.trans (shift_mod_big h x L i)

private theorem slices_disjoint {p d L : ℕ} (h : w = p * d) (hcop : p.Coprime L)
    (f : Fin w → ℂ) (x : Fin w) {i j : ℕ} (hi : i < p) (hj : j < p) (hne : i ≠ j) :
    Disjoint (gridSupport f (x + fe w (i * d)) L) (gridSupport f (x + fe w (j * d)) L) := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  have h12 := (mem_grid.mp h1).2.symm.trans (mem_grid.mp h2).2
  have he := (shift_mod x _ _).symm.trans (h12.trans (shift_mod x _ _))
  have he' := Nat.ModEq.add_left_cancel Nat.ModEq.rfl he
  have hd : d ≠ 0 := by
    intro h0
    exact NeZero.ne w (by rw [h, h0, mul_zero])
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, h] at he'
  have hi' := Nat.ModEq.mul_right_cancel' hd he'
  exact hne ((Nat.ModEq.cancel_left_of_coprime hcop hi').eq_of_lt_of_lt hi hj)

private theorem three_slices {p d L v : ℕ} (h : w = p * d) (hcop : p.Coprime L)
    (hp : 3 ≤ p) (f : Fin w → ℂ) (x : Fin w)
    (hsub : ∀ i : Fin 3, v ≤ (gridSupport f (x + fe w (i.val * d)) L).card) :
    v * 3 ≤ (gridSupport f x (p * L)).card := by
  let s := fun i : Fin 3 => gridSupport f (x + fe w (i.val * d)) L
  have hdisj : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint s := by
    intro i _ j _ hij
    exact slices_disjoint h hcop f x (lt_of_lt_of_le i.isLt hp)
      (lt_of_lt_of_le j.isLt hp) (fun he => hij (Fin.ext he))
  have hb : univ.biUnion s ⊆ gridSupport f x (p * L) := by
    intro y hy
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hy
    exact mem_grid.mpr ⟨(mem_grid.mp hi).1, lift_mod h L i.val (mem_grid.mp hi).2⟩
  calc
    v * 3 = ∑ _ : Fin 3, v := by simp [mul_comm]
    _ ≤ ∑ i : Fin 3, (s i).card := Finset.sum_le_sum (fun i _ => hsub i)
    _ = (univ.biUnion s).card := (card_biUnion hdisj).symm
    _ ≤ _ := card_le_card hb

private theorem fe_zero : fe w 0 = 0 := by
  apply Fin.ext
  simp

private theorem two_slices {p d L i : ℕ} (h : w = p * d) (hcop : p.Coprime L)
    (f : Fin w → ℂ) (x : Fin w) (hi : i < p) (hi0 : i ≠ 0) :
    (gridSupport (fun y => f y - f (y + fe w (i * d))) x L).card ≤
      (gridSupport f x (p * L)).card := by
  let D := fe w (i * d)
  let A := gridSupport f x L
  let B := gridSupport f (x + D) L
  have disj : Disjoint A B := by
    simpa only [A, B, D, zero_mul, fe_zero, add_zero] using
      slices_disjoint h hcop f x (Nat.zero_lt_of_lt hi) hi (Ne.symm hi0)
  have small : gridSupport (fun y => f y - f (y + D)) x L ⊆
      A ∪ (B.image (fun y => y - D)) := by
    intro y hy
    obtain ⟨hy0, hy1⟩ := mem_grid.mp hy
    by_cases hyf : f y = 0
    · apply mem_union_right
      exact mem_image.mpr ⟨y + D, mem_grid.mpr ⟨by intro h0; exact hy0 (by rw [hyf, h0, sub_zero]),
          (shift_mod y _ _).trans ((Nat.ModEq.add_right _ hy1).trans (shift_mod x _ _).symm)⟩,
        add_sub_cancel_right y D⟩
    · exact mem_union_left _ (mem_grid.mpr ⟨hyf, hy1⟩)
  have big : A ∪ B ⊆ gridSupport f x (p * L) := by
    intro y hy
    rcases mem_union.mp hy with ha | hb
    · refine mem_grid.mpr ⟨(mem_grid.mp ha).1, ?_⟩
      simpa only [Nat.mul_assoc] using Nat.ModEq.mul_left p (mem_grid.mp ha).2
    · exact mem_grid.mpr ⟨(mem_grid.mp hb).1, lift_mod h L i (mem_grid.mp hb).2⟩
  calc
    _ ≤ _ := card_le_card small
    _ ≤ A.card + (B.image (fun y => y - D)).card := card_union_le _ _
    _ ≤ A.card + B.card := Nat.add_le_add_left card_image_le _
    _ = (A ∪ B).card := (card_union_of_disjoint disj).symm
    _ ≤ _ := card_le_card big

private theorem difference_spectrum {p d k : ℕ} (h : w = p * d)
    (S : Finset ℕ) (f : Fin w → ℂ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ w)
    (hs : ∀ t : Fin w, tr ζ f t ≠ 0 →
        k ≤ ((insert p S).filter (fun q => q ∣ t.val)).card)
    (i : ℕ) (t : Fin w)
    (ht : tr ζ (fun y => f y - f (y + fe w (i * d))) t ≠ 0) :
    k ≤ (S.filter (fun q => q ∣ t.val)).card := by
  let D := fe w (i * d)
  have hshift := tr_shift hζ.pow_eq_one f D t
  rw [tr_sub] at ht
  have hne : tr ζ f t ≠ 0 := by
    intro h0
    rw [h0] at hshift
    have ht0 := (mul_eq_zero.mp hshift).resolve_right
      (pow_ne_zero _ (hζ.ne_zero (NeZero.ne w)))
    exact ht (by rw [ht0, h0, sub_zero])
  have hnd : ¬p ∣ t.val := by
    intro hd
    have hp : ζ ^ (t.val * D.val) = 1 := by
      rw [show D.val = (i * d) % w from rfl, pow_congr hζ.pow_eq_one
        (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)), hζ.pow_eq_one_iff_dvd]
      obtain ⟨b, hb⟩ := hd
      exact ⟨b * i, by rw [hb, h]; ring⟩
    rw [hp, mul_one] at hshift
    exact ht (sub_eq_zero.mpr hshift.symm)
  simpa only [filter_insert, if_neg hnd] using hs t hne

/-- A bound on the support in the coset through any point where f is nonzero. -/
theorem grid_support_in_coset {ζ : ℂ} (hζ : IsPrimitiveRoot ζ w) (ho : Odd w)
    (S : Finset ℕ) (hS : S ⊆ w.primeFactors) (k : ℕ) (f : Fin w → ℂ)
    (hs : ∀ t : Fin w, tr ζ f t ≠ 0 → k ≤ (S.filter (fun p => p ∣ t.val)).card)
    (x : Fin w) (hx : f x ≠ 0) :
    3 ^ k ≤ (gridSupport f x (∏ p ∈ S, p)).card := by
  induction S using Finset.induction_on generalizing k f x with
  | empty =>
    by_cases h0 : k = 0
    · rw [h0, pow_zero]
      exact Finset.card_pos.mpr ⟨x, mem_grid.mpr ⟨hx, Nat.ModEq.rfl⟩⟩
    · exfalso
      have hz : f = 0 := by
        apply tr_inj hζ
        intro t
        by_contra ht
        have ht' := hs t ht
        simp only [filter_empty, card_empty] at ht'
        omega
      exact hx (by rw [hz]; rfl)
  | @insert p S hpS ih =>
    have hS' : S ⊆ w.primeFactors := (Finset.subset_insert _ _).trans hS
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp (hS (Finset.mem_insert_self p S))
    have hp3 : 3 ≤ p := by
      have hodd := Nat.odd_iff.mp (ho.of_dvd_nat hd)
      have h2 := hp.one_lt
      omega
    obtain ⟨d, hd⟩ := hd
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes hp (Nat.mem_primeFactors.mp (hS' hq)).1).mpr
      exact fun he => hpS (he ▸ hq)
    rw [Finset.prod_insert hpS]
    cases k with
    | zero =>
      rw [pow_zero]
      exact Finset.card_pos.mpr ⟨x, mem_grid.mpr ⟨hx, Nat.ModEq.rfl⟩⟩
    | succ k =>
      by_cases hall : ∀ i : Fin 3, f (x + fe w (i.val * d)) ≠ 0
      · rw [pow_succ]
        apply three_slices hd hcop hp3 f x
        intro i
        refine ih hS' k f ?_ _ (hall i)
        intro t ht
        have hu := hs t ht
        rw [Finset.filter_insert] at hu
        split_ifs at hu
        · exact Nat.le_of_succ_le_succ (hu.trans (card_insert_le _ _))
        · exact (Nat.le_succ _).trans hu
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have hi0 : i.val ≠ 0 := by
          intro he
          rw [he, zero_mul, fe_zero, add_zero] at hi
          exact hx hi
        exact (ih hS' (k + 1) _ (difference_spectrum hd S f hζ hs i.val) x
            (by rw [hi, sub_zero]; exact hx)).trans
          (two_slices hd hcop f x (lt_of_lt_of_le i.isLt hp3) hi0)

/-- The natural number inequality needed for exchanges of order at least three. -/
theorem twice_lt_three_pow {j : ℕ} (hj : 3 ≤ j) : 2 * j < 3 ^ (j - 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
    omega

/-- Fourier support sparsity for two occupations forces large Hamming distance. -/
theorem grid_support_bound {ζ : ℂ} (hζ : IsPrimitiveRoot ζ w) (ho : Odd w)
    {a b : Fin w → ℕ} (hne : a ≠ b) {j : ℕ}
    (ha : ∀ t : Fin w, VT.Box.nu ζ a t.val ≠ 0 →
      j - 1 ≤ (w.primeFactors.filter (fun p => p ∣ t.val)).card)
    (hb : ∀ t : Fin w, VT.Box.nu ζ b t.val ≠ 0 →
      j - 1 ≤ (w.primeFactors.filter (fun p => p ∣ t.val)).card) :
    3 ^ (j - 1) ≤ (univ.filter (fun i => a i ≠ b i)).card := by
  let f : Fin w → ℂ := fun i => (a i : ℂ) - (b i : ℂ)
  have hspec (t : Fin w) (ht : tr ζ f t ≠ 0) :
      j - 1 ≤ (w.primeFactors.filter (fun p => p ∣ t.val)).card := by
    by_contra hlt
    have ha0 := not_ne_iff.mp (mt (ha t) hlt)
    have hb0 := not_ne_iff.mp (mt (hb t) hlt)
    apply ht
    rw [show tr ζ f t = VT.Box.nu ζ a t.val - VT.Box.nu ζ b t.val from
      tr_sub ζ (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) t, ha0, hb0, sub_zero]
  have hf (i : Fin w) : f i ≠ 0 ↔ a i ≠ b i := by simp [f, sub_eq_zero]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  refine (grid_support_in_coset hζ ho w.primeFactors (Finset.Subset.refl _) (j - 1)
    f hspec x ((hf x).mpr hx)).trans ?_
  exact card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (hf i).mp (mem_grid.mp hi).1⟩

/-- At each order j ≥ 3, two different occupations satisfying the frequency
hypothesis cannot be connected by any exchange of at most j particles. -/
theorem grid_separation {ζ : ℂ} (hζ : IsPrimitiveRoot ζ w) (ho : Odd w)
    {a b : Fin w → ℕ} (hne : a ≠ b) {j : ℕ} (hj : 3 ≤ j)
    (ha : ∀ t : Fin w, VT.Box.nu ζ a t.val ≠ 0 →
      j - 1 ≤ (w.primeFactors.filter (fun p => p ∣ t.val)).card)
    (hb : ∀ t : Fin w, VT.Box.nu ζ b t.val ≠ 0 →
      j - 1 ≤ (w.primeFactors.filter (fun p => p ∣ t.val)).card) :
    2 * j < (univ.filter (fun i => a i ≠ b i)).card :=
  (twice_lt_three_pow hj).trans_le (grid_support_bound hζ ho hne ha hb)

end VT.Uniform

#print axioms VT.Uniform.grid_support_in_coset
#print axioms VT.Uniform.grid_support_bound
#print axioms VT.Uniform.grid_separation
