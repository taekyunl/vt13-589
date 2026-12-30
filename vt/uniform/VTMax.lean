import VTLayers

/-! The grade-zero slice is largest among the odd subsets of a circle.
The coefficients of the finite Fourier transform are nonnegative integers. -/
noncomputable section
namespace VT.Cyclic
open Del Finset Polynomial

private theorem block {d : ℕ} {q : ℂ} (hd : 0 < d) (hq : IsPrimitiveRoot q d) :
    ∏ i ∈ range d, (X - C (q^i)) = X^d - 1 := by
  haveI : NeZero d := ⟨hd.ne'⟩
  rw [X_pow_sub_one_eq_prod hd hq]
  refine prod_bij (fun i _ => q^i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    rw [mem_nthRootsFinset hd, ← pow_mul, Nat.mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  · exact fun i hi j hj e => hq.pow_inj (mem_range.mp hi) (mem_range.mp hj) e
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := hq.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hd _).mp hz)
    exact ⟨i,mem_range.mpr hi,rfl⟩

private theorem blocks {d : ℕ} {q : ℂ} (hd : 0 < d) (hq : IsPrimitiveRoot q d)
    (h : ℕ) : ∏ i ∈ range (d*h), (X - C (q^i)) = (X^d - 1)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, prod_range_add, ih, pow_succ]
    have he : q^(d*h) = 1 := by rw [pow_mul,hq.pow_eq_one,one_pow]
    simp_rw [pow_add q (d*h),he,one_mul]
    rw [block hd hq]

private theorem negative_coeff {d h w : ℕ} (hw : w ≤ d*h) (ho : Odd w) :
    ∃ N : ℕ, (((X:ℂ[X])^d - 1)^h).coeff (d*h-w) = -(N:ℂ) := by
  refine ⟨∑ j ∈ range (h+1), if d*h-w = d*j then h.choose j else 0, ?_⟩
  rw [sub_eq_add_neg,add_pow,finsetSum_coeff,Nat.cast_sum,←sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have he : (-1:ℂ[X])^(h-j) = C ((-1:ℂ)^(h-j)) := by simp
  rw [coeff_mul_natCast,he,coeff_mul_C,←pow_mul,coeff_X_pow]
  by_cases e : d*h-w = d*j
  · have hp : Odd (h-j) := by
      have hh : d*(h-j) = w := by rw [Nat.mul_sub]; omega
      exact (Nat.odd_mul.mp (hh.symm ▸ ho : Odd (d*(h-j)))).2
    simp [e, hp.neg_one_pow]
  · simp [e]

private def phase (m w : ℕ) (q : ℂ) : ℂ :=
  ∑ s ∈ (univ : Finset (Fin m)).powersetCard w, q ^ (∑ i ∈ s, i.val)

private theorem phase_nonneg {m w : ℕ} (hm : 0 < m) (ho : Odd w)
    (q : ℂ) (hq : q^m = 1) : ∃ N : ℕ, phase m w q = (N:ℂ) := by
  by_cases hw : w ≤ m
  · obtain ⟨h,he⟩ := orderOf_dvd_of_pow_eq_one hq
    have hd : 0 < orderOf q := Nat.pos_of_dvd_of_pos ⟨h,he⟩ hm
    obtain ⟨N,hN⟩ := negative_coeff (d:=orderOf q) (h:=h) (he ▸ hw) ho
    refine ⟨N, ?_⟩
    have hf : ∏ i : Fin m, (X - C (q^i.val)) = (X^(orderOf q) - 1)^h := by
      rw [Fin.prod_univ_eq_prod_range (fun i => X - C (q^i)), he]
      exact blocks hd (IsPrimitiveRoot.orderOf q) h
    have hx := Finset.prod_X_add_C_coeff (univ : Finset (Fin m))
      (fun i => -q^i.val) (k := m-w) (by simp)
    simp only [map_neg,←sub_eq_add_neg,card_univ,Fintype.card_fin,
      Nat.sub_sub_self hw,hf] at hx
    rw [←he] at hN
    rw [hN] at hx
    apply neg_injective
    rw [hx]
    unfold phase
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    have hcard := (mem_powersetCard.mp hs).2
    conv_rhs => simp only [←neg_one_mul (q^_)]
    rw [prod_mul_distrib,prod_const,hcard,ho.neg_one_pow,neg_one_mul,prod_pow_eq_pow_sum]
  · refine ⟨0, ?_⟩
    have he : (univ : Finset (Fin m)).powersetCard w = ∅ := by
      rw [←card_eq_zero,card_powersetCard,card_univ,Fintype.card_fin]
      exact Nat.choose_eq_zero_of_lt (lt_of_not_ge hw)
    simp [phase, he]

private theorem root_test {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : IsPrimitiveRoot z m)
    (a b : ℕ) : ∑ j ∈ range m, (z^j)^b * ((z^a)⁻¹)^j =
      (if b ≡ a [MOD m] then (m:ℂ) else 0) := by
  have hz' : z ≠ 0 := hz.ne_zero hm.ne'
  have he (i : ℕ) : z^(i % m) = z^i := by rw [hz.eq_orderOf,pow_mod_orderOf]
  have hi : z^b * (z^a)⁻¹ = 1 ↔ b ≡ a [MOD m] := by
    rw [mul_inv_eq_one₀ (pow_ne_zero _ hz')]
    constructor
    · intro h
      exact hz.pow_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) (by rw [he,he,h])
    · intro h
      exact (he b).symm.trans ((congrArg (fun i => z^i) (show b%m = a%m from h)).trans (he a))
  have hmul (j : ℕ) : (z^j)^b * ((z^a)⁻¹)^j = (z^b * (z^a)⁻¹)^j := by
    rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm j]
  simp_rw [hmul]
  by_cases h : b ≡ a [MOD m]
  · simp [hi.mpr h,h]
  · rw [if_neg h]
    apply (mul_eq_zero.mp (show (∑ j ∈ range m, (z^b * (z^a)⁻¹)^j) *
      (z^b * (z^a)⁻¹ - 1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr (mt hi.mp h))
    rw [geom_sum_mul,mul_pow,inv_pow,←pow_mul,←pow_mul,Nat.mul_comm b m,Nat.mul_comm a m,
      pow_mul,pow_mul,hz.pow_eq_one]
    simp

private theorem count_by_proj {n w : ℕ} (ho : Odd w) (a : ℕ) :
    ((univ : Finset (Fin (n+1))).powersetCard w |>.filter
      (fun s => (∑ i ∈ s, i.val) ≡ a [MOD n+1])).card = (slice n w a).card := by
  have odd {s : Finset (Fin (n+1))} (hs : s ∈ univ.powersetCard w) : Odd s.card :=
    by rw [(mem_powersetCard.mp hs).2]; exact ho
  refine card_bij (fun s _ => proj s) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hm,he⟩ := mem_filter.mp hs
    exact mem_slice.mpr ⟨proj_length _,(proj_layer s (odd hm)).trans
      (mem_powersetCard.mp hm).2, by rwa [score_proj]⟩
  · exact fun _ hs _ ht => proj_inj (odd (mem_filter.mp hs).1) (odd (mem_filter.mp ht).1)
  · intro x hx
    obtain ⟨hl,hw,he⟩ := mem_slice.mp hx
    obtain ⟨s,hs,rfl⟩ := proj_surj x hl
    rw [proj_layer s hs] at hw
    rw [score_proj] at he
    exact ⟨s,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hw⟩,he⟩,rfl⟩

private theorem fourier {n w : ℕ} (ho : Odd w) {z : ℂ} (hz : IsPrimitiveRoot z (n+1)) (a : ℕ) :
    ∑ j ∈ range (n+1), phase (n+1) w (z^j) * ((z^a)⁻¹)^j =
      ((slice n w a).card : ℂ) * ((n+1:ℕ):ℂ) := by
  unfold phase
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [root_test (Nat.succ_pos n) hz]
  rw [←count_by_proj ho,←sum_boole,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  split <;> simp_all

theorem slice_max (n w a : ℕ) (ho : Odd w) : (slice n w a).card ≤ (slice n w 0).card := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (n+1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)⟩
  have hp (j : ℕ) : ∃ N : ℕ, phase (n+1) w (z^j) = (N:ℂ) := by
    apply phase_nonneg (Nat.succ_pos n) ho
    rw [←pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have hnorm (j : ℕ) : ‖phase (n+1) w (z^j) * ((z^a)⁻¹)^j‖ =
      (phase (n+1) w (z^j)).re := by
    obtain ⟨N,e⟩ := hp j
    simp [e,norm_pow,hz.norm'_eq_one (Nat.succ_ne_zero n)]
  have h0 := congrArg Complex.re (fourier ho hz 0)
  simp only [pow_zero,inv_one,one_pow,mul_one,Complex.re_sum,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero] at h0
  have h := norm_sum_le (range (n+1)) (fun j => phase (n+1) w (z^j) * ((z^a)⁻¹)^j)
  rw [fourier ho hz a,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at h
  simp_rw [hnorm] at h
  rw [h0] at h
  exact_mod_cast le_of_mul_le_mul_right h (by positivity : (0:ℝ) < ((n+1:ℕ):ℝ))

end VT.Cyclic

#print axioms VT.Cyclic.slice_max

