import VTCompDefs
import VTVanish

/-! Galois invariance of the vanishing of μ_K(j): μ_K(j) = 0 depends only on gcd(j, m). -/
noncomputable section
namespace VT.Comp
open Finset Polynomial VT.Grade

variable {m : ℕ} [NeZero m]

/-- μ_K(j) depends only on j mod m. -/
theorem mu_congr {θ : ℂ} (hθ : θ ^ m = 1) (K : Finset (Fin m)) {j j' : ℕ}
    (h : j ≡ j' [MOD m]) : mu θ K j = mu θ K j' := by
  unfold mu
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact pow_congr hθ (Nat.ModEq.mul_right _ h)

/-- A vanishing μ_K(j) stays vanishing under multiplication of j by a unit. -/
theorem mu_galois {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (K : Finset (Fin m)) {j : ℕ}
    (h : mu θ K j = 0) {u : ℕ} (hu : u.Coprime m) : mu θ K (u * j) = 0 := by
  have hm : 0 < m := Nat.pos_of_neZero m
  let P : ℚ[X] := ∑ k ∈ K, X ^ (j * k.val)
  have hP : aeval θ P = 0 := by simpa [P, mu] using h
  have hd : minpoly ℚ θ ∣ P := minpoly.dvd ℚ θ hP
  have hθu : IsPrimitiveRoot (θ ^ u) m := hθ.pow_of_coprime u hu
  rw [← cyclotomic_eq_minpoly_rat hθ hm, cyclotomic_eq_minpoly_rat hθu hm] at hd
  obtain ⟨Q, hQ⟩ := hd
  have hz : aeval (θ ^ u) P = 0 := by rw [hQ, map_mul, minpoly.aeval, zero_mul]
  have e : mu θ K (u * j) = aeval (θ ^ u) P := by
    simp only [mu, P, map_sum, map_pow, aeval_X, ← pow_mul, mul_assoc]
  rw [e, hz]

/-- If gcd(j, m) = gcd(j', m), then j' ≡ u j (mod m) for some u coprime to m. -/
theorem exists_unit_of_gcd {j j' : ℕ} (h : Nat.gcd j m = Nat.gcd j' m) :
    ∃ u : ℕ, u.Coprime m ∧ u * j ≡ j' [MOD m] := by
  have hm : 0 < m := Nat.pos_of_neZero m
  have hg0 : 0 < Nat.gcd j m := Nat.gcd_pos_of_pos_right _ hm
  have ha : (j / Nat.gcd j m).Coprime (m / Nat.gcd j m) := Nat.coprime_div_gcd_div_gcd hg0
  have hb : (j' / Nat.gcd j m).Coprime (m / Nat.gcd j m) := by
    have := Nat.coprime_div_gcd_div_gcd (m := j') (n := m) (h ▸ hg0)
    rwa [← h] at this
  have hgM : Nat.gcd j m * (m / Nat.gcd j m) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right j m)
  have hMm : m / Nat.gcd j m ∣ m := ⟨Nat.gcd j m, by rw [mul_comm]; exact hgM.symm⟩
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective hMm
    (ZMod.unitOfCoprime _ hb * (ZMod.unitOfCoprime _ ha)⁻¹)
  refine ⟨(U : ZMod m).val, ZMod.val_coe_unit_coprime U, ?_⟩
  have key : (((U : ZMod m).val * (j / Nat.gcd j m) : ℕ) : ZMod (m / Nat.gcd j m)) =
      ((j' / Nat.gcd j m : ℕ) : ZMod (m / Nat.gcd j m)) := by
    have h1 : (((U : ZMod m).val : ℕ) : ZMod (m / Nat.gcd j m)) =
        ((ZMod.unitsMap hMm U : (ZMod (m / Nat.gcd j m))ˣ) : ZMod (m / Nat.gcd j m)) := by
      rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
    rw [Nat.cast_mul, h1, hU, ← ZMod.coe_unitOfCoprime _ ha, ← ZMod.coe_unitOfCoprime _ hb,
      Units.val_mul, Units.inv_mul_cancel_right]
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp key
  have hmod2 := Nat.ModEq.mul_left' (Nat.gcd j m) hmod
  rw [hgM] at hmod2
  have e1 : Nat.gcd j m * ((U : ZMod m).val * (j / Nat.gcd j m)) = (U : ZMod m).val * j := by
    rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_left j m)]
  have e2 : Nat.gcd j m * (j' / Nat.gcd j m) = j' := by
    rw [h, Nat.mul_div_cancel' (Nat.gcd_dvd_left j' m)]
  rwa [e1, e2] at hmod2

/-- Lemma divisors (a): the vanishing of μ_K(j) depends only on gcd(j, m). -/
theorem mu_orbit {θ : ℂ} (hθ : IsPrimitiveRoot θ m) (K : Finset (Fin m)) {j j' : ℕ}
    (h : Nat.gcd j m = Nat.gcd j' m) (hj : mu θ K j ≠ 0) : mu θ K j' ≠ 0 := by
  intro h0
  obtain ⟨u, hu, hmod⟩ := exists_unit_of_gcd h.symm
  apply hj
  rw [← mu_congr hθ.pow_eq_one K hmod]
  exact mu_galois hθ K h0 hu

end VT.Comp
