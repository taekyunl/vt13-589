import VTCompDefs
import VTVanish

/-! The exchange lemma (Lemma 7.5) by symmetric functions.
If two disjoint sets T, T' of residues mod m with at most three elements
have the same sum mod m and the same sum of m-th roots of unity, they are
empty. The power sums give e₁, the sum mod m gives e₃, and conjugation
gives e₂ = e₃ · conj e₁, so the two sets of roots have the same monic
polynomial. -/
noncomputable section
namespace VT.Comp
open Finset

variable {m : ℕ} [NeZero m]

theorem conj_root {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (k : ℕ) :
    (starRingEnd ℂ) (θ ^ k) = (θ ^ k)⁻¹ := by
  have h1 : ‖θ ^ k‖ = 1 := by
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hθ.pow_eq_one (NeZero.ne m), one_pow]
  exact (Complex.inv_eq_conj h1).symm

theorem root_inj {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {a b : Fin m}
    (h : θ ^ a.val = θ ^ b.val) : a = b :=
  Fin.ext (hθ.pow_inj a.isLt b.isLt h)

theorem exchange {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {T T' : Finset (Fin m)}
    (hd : Disjoint T T') (hc : T.card = T'.card) (h3 : T.card ≤ 3)
    (hs : (∑ t ∈ T, t.val) ≡ (∑ t ∈ T', t.val) [MOD m])
    (hμ : ∑ t ∈ T, θ ^ t.val = ∑ t ∈ T', θ ^ t.val) : T = ∅ := by
  have hθm := hθ.pow_eq_one
  have hne : ∀ k : ℕ, θ ^ k ≠ 0 := fun k => pow_ne_zero _ (hθ.ne_zero (NeZero.ne m))
  have hprod : ∏ t ∈ T, θ ^ t.val = ∏ t ∈ T', θ ^ t.val := by
    rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
    exact VT.Grade.pow_congr hθm hs
  have hinv : ∑ t ∈ T, (θ ^ t.val)⁻¹ = ∑ t ∈ T', (θ ^ t.val)⁻¹ := by
    have := congrArg (starRingEnd ℂ) hμ
    simpa only [map_sum, conj_root hθ] using this
  by_contra hT
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hT
  set A := θ ^ a.val
  have key : ∏ t ∈ T', (A - θ ^ t.val) = 0 := by
    have hpos : 0 < T.card := card_pos.mpr ⟨a, ha⟩
    interval_cases hk : T.card
    · obtain ⟨x, rfl⟩ := card_eq_one.mp hk
      obtain ⟨y, rfl⟩ := card_eq_one.mp hc.symm
      rw [mem_singleton] at ha
      subst ha
      simp only [sum_singleton] at hμ
      simp [A, hμ]
    · obtain ⟨x1, x2, h12, rfl⟩ := card_eq_two.mp hk
      obtain ⟨y1, y2, g12, rfl⟩ := card_eq_two.mp hc.symm
      rw [sum_pair h12, sum_pair g12] at hμ
      rw [prod_pair h12, prod_pair g12] at hprod
      rw [prod_pair g12]
      have hA : (A - θ ^ x1.val) * (A - θ ^ x2.val) = 0 := by
        rcases mem_insert.mp ha with h | h
        · simp [A, h]
        · rw [mem_singleton] at h; simp [A, h]
      linear_combination hA + A * hμ - hprod
    · obtain ⟨x1, x2, x3, h12, h13, h23, rfl⟩ := card_eq_three.mp hk
      obtain ⟨y1, y2, y3, g12, g13, g23, rfl⟩ := card_eq_three.mp hc.symm
      have hx : x1 ∉ ({x2, x3} : Finset (Fin m)) := by simp [h12, h13]
      have hy : y1 ∉ ({y2, y3} : Finset (Fin m)) := by simp [g12, g13]
      rw [sum_insert hx, sum_pair h23, sum_insert hy, sum_pair g23] at hμ hinv
      rw [prod_insert hx, prod_pair h23, prod_insert hy, prod_pair g23] at hprod
      rw [prod_insert hy, prod_pair g23]
      set X1 := θ ^ x1.val
      set X2 := θ ^ x2.val
      set X3 := θ ^ x3.val
      set Y1 := θ ^ y1.val
      set Y2 := θ ^ y2.val
      set Y3 := θ ^ y3.val
      have e2 : ∀ U1 U2 U3 : ℂ, U1 ≠ 0 → U2 ≠ 0 → U3 ≠ 0 →
          U1 * U2 + U2 * U3 + U3 * U1 = U1 * (U2 * U3) * (U1⁻¹ + (U2⁻¹ + U3⁻¹)) := by
        intro U1 U2 U3 n1 n2 n3
        have i1 := mul_inv_cancel₀ n1
        have i2 := mul_inv_cancel₀ n2
        have i3 := mul_inv_cancel₀ n3
        linear_combination (-(U2 * U3)) * i1 + (-(U1 * U3)) * i2 + (-(U1 * U2)) * i3
      have e2X := e2 X1 X2 X3 (hne _) (hne _) (hne _)
      have e2Y := e2 Y1 Y2 Y3 (hne _) (hne _) (hne _)
      have he2 : X1 * X2 + X2 * X3 + X3 * X1 = Y1 * Y2 + Y2 * Y3 + Y3 * Y1 := by
        rw [e2X, e2Y, hprod, hinv]
      have hA : (A - X1) * (A - X2) * (A - X3) = 0 := by
        rcases mem_insert.mp ha with h | h
        · simp [A, X1, h]
        rcases mem_insert.mp h with h | h
        · simp [A, X2, h]
        · rw [mem_singleton] at h; simp [A, X3, h]
      linear_combination hA + A ^ 2 * hμ - A * he2 + hprod
  obtain ⟨t, ht, h0⟩ := prod_eq_zero_iff.mp key
  have := root_inj hθ (sub_eq_zero.mp h0)
  subst this
  exact disjoint_left.mp hd ha ht

/-- Lemma 7.5 for sets: two vanishing sets of the same size that differ in
at most three elements and have the same sum mod m are equal. -/
theorem exchange_sets {θ : ℂ} (hθ : IsPrimitiveRoot θ m) {K K' : Finset (Fin m)}
    (hcard : K.card = K'.card) (h3 : (K \ K').card ≤ 3)
    (hv : mu θ K 1 = 0) (hv' : mu θ K' 1 = 0)
    (hs : (∑ k ∈ K, k.val) ≡ (∑ k ∈ K', k.val) [MOD m]) : K = K' := by
  have c1 := card_sdiff_add_card_inter K K'
  have c2 := card_sdiff_add_card_inter K' K
  rw [inter_comm] at c2
  have hc : (K \ K').card = (K' \ K).card := by omega
  have s1 := sum_inter_add_sum_sdiff K K' (fun k : Fin m => k.val)
  have s2 := sum_inter_add_sum_sdiff K' K (fun k : Fin m => k.val)
  rw [inter_comm] at s2
  have t1 := sum_inter_add_sum_sdiff K K' (fun k : Fin m => θ ^ k.val)
  have t2 := sum_inter_add_sum_sdiff K' K (fun k : Fin m => θ ^ k.val)
  rw [inter_comm] at t2
  have hv1 : ∑ k ∈ K, θ ^ k.val = 0 := by simpa [mu] using hv
  have hv2 : ∑ k ∈ K', θ ^ k.val = 0 := by simpa [mu] using hv'
  have hT : K \ K' = ∅ := by
    refine exchange hθ disjoint_sdiff_sdiff hc h3 ?_ ?_
    · rw [← s1, ← s2] at hs
      exact Nat.ModEq.add_left_cancel' _ hs
    · rw [hv1] at t1
      rw [hv2] at t2
      linear_combination t1 - t2
  have hsub : K ⊆ K' := sdiff_eq_empty_iff_subset.mp hT
  exact eq_of_subset_of_card_le hsub hcard.symm.le

end VT.Comp

#print axioms VT.Comp.exchange
#print axioms VT.Comp.exchange_sets
