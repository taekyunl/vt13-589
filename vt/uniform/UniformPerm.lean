import VTGapDefs

/-! Adapted from the project's VTGapPerm.lean draft of 2026-12-27,
through the statement and proof of hall_cond. The move lifting and theorem
boxCover_of_inj below are separate from that draft.

Orbit sums and Hall's condition on rotation orbits (paper, section "The gap picture").

For a primitive k-th root of unity χ the orbit sum P_χ f = Σ_{s<k} χ^{-s} Tr^s f satisfies
Tr (P_χ f) = χ P_χ f. For an aperiodic gap vector g the vectors v = P_χ x^g, one per rotation
orbit, are linearly independent elements of V_χ, and P_χ x^h = 0 for periodic h. A move supported
operator Γ commuting with Tr maps v_X into the span of the v_Y over the aperiodic orbits Y reached
from X by one move. If Γ is injective on V_χ this gives Hall's condition on aperiodic orbits, and
Hall's marriage theorem gives the box statement `BoxCover k N`. -/
noncomputable section
open Finset MvPolynomial Fin.NatCast Fin.CommRing

namespace VT.Uniform
open VT.Gap
namespace Rotation

variable {k : ℕ} [NeZero k]

/-! ### Rotations and moves of gap vectors -/

theorem rot_iterate (g : Fin k → ℕ) (n : ℕ) : rot^[n] g = fun i => g (i + (n : Fin k)) := by
  induction n generalizing g with
  | zero => funext i; simp
  | succ n ih =>
    funext i
    rw [Function.iterate_succ_apply, ih]
    simp only [rot, Nat.cast_succ, add_assoc]

theorem rot_iterate_k (g : Fin k → ℕ) : rot^[k] g = g := by
  rw [rot_iterate]; funext i; simp

theorem rot_injective : Function.Injective (rot : (Fin k → ℕ) → (Fin k → ℕ)) := by
  intro g g' h
  funext i
  have := congrFun h (i - 1)
  simpa [rot] using this

theorem sameOrbit_refl (g : Fin k → ℕ) : SameOrbit g g := ⟨0, rfl⟩

theorem sameOrbit_trans {g g' g'' : Fin k → ℕ} (h1 : SameOrbit g g') (h2 : SameOrbit g' g'') :
    SameOrbit g g'' := by
  obtain ⟨s, rfl⟩ := h1
  obtain ⟨t, rfl⟩ := h2
  exact ⟨t + s, Function.iterate_add_apply _ _ _ _⟩

theorem sameOrbit_symm {g g' : Fin k → ℕ} (h : SameOrbit g g') : SameOrbit g' g := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨(k - 1) * s, ?_⟩
  rw [← Function.iterate_add_apply]
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have e : (k - 1) * s + s = k * s := by
    calc (k - 1) * s + s = (k - 1 + 1) * s := by ring
    _ = k * s := by rw [Nat.sub_add_cancel hk]
  have hid : rot^[k] = (id : (Fin k → ℕ) → (Fin k → ℕ)) := funext rot_iterate_k
  rw [e, Function.iterate_mul, hid, Function.iterate_id]
  rfl

/-- The orbit relation as a setoid. -/
def orbS (k : ℕ) [NeZero k] : Setoid (Fin k → ℕ) :=
  ⟨SameOrbit, ⟨fun g => sameOrbit_refl g, fun h => sameOrbit_symm h,
    fun h1 h2 => sameOrbit_trans h1 h2⟩⟩

/-- Rotation orbits of gap vectors. -/
abbrev Orb (k : ℕ) [NeZero k] := Quotient (orbS k)

/-- The orbit of a gap vector. -/
def orb (g : Fin k → ℕ) : Orb k := Quotient.mk (orbS k) g

/-- The chosen representative of an orbit. -/
def rep (X : Orb k) : Fin k → ℕ := Quotient.out X

theorem orb_eq_iff {g g' : Fin k → ℕ} : orb g = orb g' ↔ SameOrbit g g' := by
  unfold orb
  constructor
  · intro h; exact Quotient.exact h
  · intro h; exact Quotient.sound h

theorem orb_rep (X : Orb k) : orb (rep X) = X := Quotient.out_eq X

theorem rep_orb (g : Fin k → ℕ) : SameOrbit (rep (orb g)) g := Quotient.mk_out (s := orbS k) g

theorem total_rot (g : Fin k → ℕ) : total (rot g) = total g := by
  unfold total rot
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)

theorem total_iterate (g : Fin k → ℕ) (n : ℕ) : total (rot^[n] g) = total g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, total_rot]

theorem total_of_sameOrbit {g g' : Fin k → ℕ} (h : SameOrbit g g') : total g' = total g := by
  obtain ⟨s, rfl⟩ := h
  exact total_iterate g s

theorem aper_of_sameOrbit {g g' : Fin k → ℕ} (h : SameOrbit g g') (ha : Aper g) : Aper g' := by
  obtain ⟨n, rfl⟩ := h
  intro s hs
  apply ha s
  apply rot_injective.iterate n
  rw [← Function.iterate_add_apply, Nat.add_comm n s, Function.iterate_add_apply, hs]

theorem total_mv (g : Fin k → ℕ) (i : Fin k) (hi : 1 ≤ g i) : total (mv g i) = total g := by
  unfold total mv
  have h1 : ∑ j : Fin k, (if j = i - 1 then 1 else 0 : ℕ) = 1 := by simp
  have h2 : ∑ j : Fin k, (if j = i then 1 else 0 : ℕ) = 1 := by simp
  rw [Finset.sum_add_distrib, h1, ← h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs with h
  · subst h; omega
  · simp

theorem mv_rot (g : Fin k → ℕ) (i : Fin k) : mv (rot g) i = rot (mv g (i + 1)) := by
  funext j
  have e1 : (j + 1 = i + 1) ↔ j = i := add_left_inj 1
  have e2 : (j + 1 = i + 1 - 1) ↔ j = i - 1 := by
    rw [add_sub_cancel_right, eq_sub_iff_add_eq]
  simp only [mv, rot, e1, e2]

theorem mv_iterate (g : Fin k → ℕ) (n : ℕ) (i : Fin k) :
    mv (rot^[n] g) i = rot^[n] (mv g (i + (n : Fin k))) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', mv_rot, ih, ← Function.iterate_succ_apply' rot]
    congr 2
    push_cast
    ring

/-! ### Monomials, the translation and the orbit sum -/

/-- The monomial x^g. -/
def mon (g : Fin k → ℕ) : Poly k := monomial (Finsupp.equivFunOnFinite.symm g) 1

omit [NeZero k] in
theorem mon_coe (h : Fin k →₀ ℕ) : mon ⇑h = monomial h 1 := by
  unfold mon; rw [Finsupp.equivFunOnFinite_symm_coe]

theorem Tr_mon (g : Fin k → ℕ) : Tr (mon g) = mon (rot g) := by
  have hd : Finsupp.mapDomain (fun i : Fin k => i - 1) (Finsupp.equivFunOnFinite.symm g) =
      Finsupp.equivFunOnFinite.symm (rot g) := by
    ext j
    have h := Finsupp.mapDomain_apply (sub_left_injective (b := (1 : Fin k)))
      (Finsupp.equivFunOnFinite.symm g) (j + 1)
    simp only [add_sub_cancel_right] at h
    rw [h]
    simp [rot]
  unfold Tr mon
  rw [rename_monomial, hd]

theorem Tr_iter_mon (g : Fin k → ℕ) (n : ℕ) :
    (⇑(Tr (k := k)))^[n] (mon g) = mon (rot^[n] g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Tr_mon, ih]

theorem Tr_iter (n : ℕ) (f : Poly k) :
    (⇑(Tr (k := k)))^[n] f = rename (fun i : Fin k => i - (n : Fin k)) f := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero]
    exact (rename_id_apply f).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    show rename (fun i : Fin k => i - 1) (rename _ f) = _
    rw [rename_rename]
    congr 2
    funext i
    simp only [Function.comp, Nat.cast_succ, sub_sub]

theorem Tr_iter_k (f : Poly k) : (⇑(Tr (k := k)))^[k] f = f := by
  rw [Tr_iter, Fin.natCast_self]
  simp only [sub_zero]
  exact rename_id_apply f

/-- The orbit sum P_χ f = Σ_{s<k} χ^{-s} Tr^s f. -/
def Pχ (χ : ℂ) : Poly k →ₗ[ℂ] Poly k :=
  ∑ s ∈ Finset.range k, (χ⁻¹) ^ s • (rename (fun i : Fin k => i - (s : Fin k))).toLinearMap

theorem Pχ_apply (χ : ℂ) (f : Poly k) :
    Pχ χ f = ∑ s ∈ Finset.range k, (χ⁻¹) ^ s • (⇑(Tr (k := k)))^[s] f := by
  simp only [Pχ, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, Tr_iter]

theorem Tr_Pχ {χ : ℂ} (hχ : IsPrimitiveRoot χ k) (f : Poly k) :
    Tr (Pχ χ f) = χ • Pχ χ f := by
  have hχ0 : χ ≠ 0 := hχ.ne_zero (NeZero.ne k)
  let a : ℕ → Poly k := fun s => (χ⁻¹) ^ s • (⇑(Tr (k := k)))^[s] f
  have hstep : ∀ s, Tr (a s) = χ • a (s + 1) := by
    intro s
    simp only [a, map_smul, smul_smul, Function.iterate_succ_apply']
    congr 1
    rw [pow_succ, mul_comm χ, mul_assoc, inv_mul_cancel₀ hχ0, mul_one]
  have hk : a k = a 0 := by
    simp only [a, Tr_iter_k, inv_pow, hχ.pow_eq_one, inv_one, pow_zero, Function.iterate_zero, id]
  rw [Pχ_apply]
  change Tr (∑ s ∈ range k, a s) = χ • ∑ s ∈ range k, a s
  rw [map_sum]
  simp_rw [hstep]
  rw [← Finset.smul_sum]
  congr 1
  have e1 := Finset.sum_range_succ a k
  have e2 := Finset.sum_range_succ' a k
  rw [hk] at e1
  exact add_right_cancel (e2.symm.trans e1)

theorem Tr_iter_Pχ {χ : ℂ} (hχ : IsPrimitiveRoot χ k) (d : ℕ) (f : Poly k) :
    (⇑(Tr (k := k)))^[d] (Pχ χ f) = χ ^ d • Pχ χ f := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, Tr_Pχ hχ, smul_smul, pow_succ]

theorem Pχ_Tr (χ : ℂ) (f : Poly k) : Pχ χ (Tr f) = Tr (Pχ χ f) := by
  rw [Pχ_apply, Pχ_apply, map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_smul, ← Function.iterate_succ_apply' (⇑(Tr (k := k))), Function.iterate_succ_apply]

theorem Pχ_Tr_iter (χ : ℂ) (d : ℕ) (f : Poly k) :
    Pχ χ ((⇑(Tr (k := k)))^[d] f) = (⇑(Tr (k := k)))^[d] (Pχ χ f) := by
  have hcomm : Function.Commute (⇑(Pχ χ)) (⇑(Tr (k := k))) := fun f => Pχ_Tr χ f
  exact hcomm.iterate_right d f

theorem Γ_Pχ (Γ : Poly k →ₗ[ℂ] Poly k) (hc : ∀ f, Γ (Tr f) = Tr (Γ f)) (χ : ℂ) (f : Poly k) :
    Γ (Pχ χ f) = Pχ χ (Γ f) := by
  have hcomm : Function.Commute (⇑Γ) (⇑(Tr (k := k))) := fun f => hc f
  rw [Pχ_apply, Pχ_apply, map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [map_smul, hcomm.iterate_right s f]

theorem Pχ_mon_rot {χ : ℂ} (hχ : IsPrimitiveRoot χ k) (g : Fin k → ℕ) (n : ℕ) :
    Pχ χ (mon (rot^[n] g)) = χ ^ n • Pχ χ (mon g) := by
  rw [← Tr_iter_mon, Pχ_Tr_iter, Tr_iter_Pχ hχ]

theorem Pχ_mon_periodic {χ : ℂ} (hχ : IsPrimitiveRoot χ k) {h : Fin k → ℕ} (hp : ¬ Aper h) :
    Pχ χ (mon h) = 0 := by
  simp only [Aper, not_forall] at hp
  obtain ⟨d, hd, hnd⟩ := hp
  have e1 : Pχ χ (mon h) = χ ^ d • Pχ χ (mon h) := by
    calc Pχ χ (mon h) = Pχ χ (mon (rot^[d] h)) := by rw [hd]
    _ = χ ^ d • Pχ χ (mon h) := Pχ_mon_rot hχ h d
  have hne : χ ^ d ≠ 1 := fun h1 => hnd ((hχ.pow_eq_one_iff_dvd d).mp h1)
  have h0 : (χ ^ d - 1) • Pχ χ (mon h) = 0 := by rw [sub_smul, one_smul, ← e1, sub_self]
  exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

/-! ### Coefficients -/

omit [NeZero k] in
theorem coeff_mon (g h : Fin k → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm h) (mon g) = if g = h then 1 else 0 := by
  unfold mon
  rw [coeff_monomial]
  simp

theorem coeff_Pχ_mon (χ : ℂ) (g h : Fin k → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm h) (Pχ χ (mon g)) =
      ∑ s ∈ Finset.range k, (χ⁻¹) ^ s * (if rot^[s] g = h then 1 else 0) := by
  rw [Pχ_apply, coeff_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [coeff_smul, Tr_iter_mon, coeff_mon, smul_eq_mul]

theorem coeff_Pχ_self (χ : ℂ) {g : Fin k → ℕ} (hg : Aper g) :
    coeff (Finsupp.equivFunOnFinite.symm g) (Pχ χ (mon g)) = 1 := by
  rw [coeff_Pχ_mon, Finset.sum_eq_single 0]
  · simp
  · intro s hs hs0
    have : ¬ rot^[s] g = g := fun h =>
      hs0 (Nat.eq_zero_of_dvd_of_lt (hg s h) (Finset.mem_range.mp hs))
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.pos_of_neZero k)) h

theorem coeff_Pχ_other (χ : ℂ) {g h : Fin k → ℕ} (hgh : ¬ SameOrbit g h) :
    coeff (Finsupp.equivFunOnFinite.symm h) (Pχ χ (mon g)) = 0 := by
  rw [coeff_Pχ_mon]
  refine Finset.sum_eq_zero (fun s _ => ?_)
  have : ¬ rot^[s] g = h := fun e => hgh ⟨s, e⟩
  simp [this]

/-! ### The eigenspace V_χ -/

/-- V_χ in degree N as a submodule. -/
def Vsub (N : ℕ) (χ : ℂ) : Submodule ℂ (Poly k) :=
  homogeneousSubmodule (Fin k) ℂ N ⊓
    LinearMap.ker ((Tr (k := k)).toLinearMap - χ • LinearMap.id)

theorem mem_Vsub {N : ℕ} {χ : ℂ} {f : Poly k} : f ∈ Vsub N χ ↔ InV N χ f := by
  simp [Vsub, InV, mem_homogeneousSubmodule, sub_eq_zero]

omit [NeZero k] in
theorem mon_isHomogeneous (g : Fin k → ℕ) : (mon g).IsHomogeneous (total g) := by
  unfold mon
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  simp [total]

theorem Pχ_mon_mem {χ : ℂ} (hχ : IsPrimitiveRoot χ k) (g : Fin k → ℕ) :
    Pχ χ (mon g) ∈ Vsub (total g) χ := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · rw [Pχ_apply]
    refine Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ ?_)
    rw [mem_homogeneousSubmodule, Tr_iter_mon, ← total_iterate g s]
    exact mon_isHomogeneous _
  · have := Tr_Pχ hχ (mon g)
    simp [this]

/-! ### Hall's condition on aperiodic orbits -/

/-- An aperiodic orbit of total N. -/
def good (N : ℕ) (X : Orb k) : Prop := total (rep X) = N ∧ Aper (rep X)

/-- Aperiodic orbits of total N. -/
abbrev Idx (k N : ℕ) [NeZero k] := {X : Orb k // good N X}

theorem good_orb {N : ℕ} {g : Fin k → ℕ} (hg : total g = N) (ha : Aper g) : good N (orb g) :=
  ⟨(total_of_sameOrbit (rep_orb g)).symm.trans hg,
    aper_of_sameOrbit (sameOrbit_symm (rep_orb g)) ha⟩

open scoped Classical in
/-- The aperiodic orbits reached from X by one move of its representative. -/
def nbr (N : ℕ) (X : Idx k N) : Finset (Idx k N) :=
  ((Finset.univ.filter (fun i => 1 ≤ rep X.1 i)).image (fun i => orb (mv (rep X.1) i))).subtype
    (good N)

theorem mem_nbr {N : ℕ} {X Y : Idx k N} :
    Y ∈ nbr N X ↔ ∃ i, 1 ≤ rep X.1 i ∧ orb (mv (rep X.1) i) = Y.1 := by
  simp [nbr, Finset.mem_subtype, Finset.mem_image, Finset.mem_filter]

theorem v_linInd {N : ℕ} (χ : ℂ) :
    LinearIndependent ℂ (fun X : Idx k N => Pχ χ (mon (rep X.1))) := by
  rw [linearIndependent_iff']
  intro s c hs X hX
  have := congrArg (coeff (Finsupp.equivFunOnFinite.symm (rep X.1))) hs
  rw [coeff_sum, coeff_zero, Finset.sum_eq_single X] at this
  · rwa [coeff_smul, coeff_Pχ_self χ X.2.2, smul_eq_mul, mul_one] at this
  · intro Y _ hYX
    rw [coeff_smul, coeff_Pχ_other, smul_eq_mul, mul_zero]
    intro hso
    apply hYX
    apply Subtype.ext
    rw [← orb_rep Y.1, ← orb_rep X.1]
    exact orb_eq_iff.mpr hso
  · intro hXs
    exact absurd hX hXs

/-- The orbit sum of the representative of an aperiodic orbit. -/
def vv (χ : ℂ) {N : ℕ} (X : Idx k N) : Poly k := Pχ χ (mon (rep X.1))

theorem Γv_mem {χ : ℂ} (hχ : IsPrimitiveRoot χ k) {N : ℕ}
    (Γ : Poly k →ₗ[ℂ] Poly k) (hmv : MoveSupported Γ) (hc : ∀ f, Γ (Tr f) = Tr (Γ f))
    (X : Idx k N) (T : Finset (Idx k N)) (hT : nbr N X ⊆ T) :
    Γ (vv χ X) ∈ Submodule.span ℂ (Set.range (fun Y : T => vv χ Y.1)) := by
  unfold vv
  rw [Γ_Pχ Γ hc, (Γ (mon (rep X.1))).as_sum, map_sum]
  refine Submodule.sum_mem _ (fun h hh => ?_)
  have e : monomial h (coeff h (Γ (mon (rep X.1)))) =
      coeff h (Γ (mon (rep X.1))) • monomial h (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨i, hi, hhi⟩ := hmv (Finsupp.equivFunOnFinite.symm (rep X.1)) h hh
  rw [Finsupp.coe_equivFunOnFinite_symm] at hi hhi
  rw [← mon_coe, hhi]
  by_cases ha : Aper (mv (rep X.1) i)
  · have hgood : good N (orb (mv (rep X.1) i)) :=
      good_orb ((total_mv _ i hi).trans X.2.1) ha
    have hYT : (⟨orb (mv (rep X.1) i), hgood⟩ : Idx k N) ∈ T :=
      hT (mem_nbr.mpr ⟨i, hi, rfl⟩)
    obtain ⟨n, hn⟩ := rep_orb (mv (rep X.1) i)
    rw [← hn, Pχ_mon_rot hχ]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨⟨orb (mv (rep X.1) i), hgood⟩, hYT⟩, rfl⟩
  · rw [Pχ_mon_periodic hχ ha]
    exact Submodule.zero_mem _

theorem hall_cond {χ : ℂ} (hχ : IsPrimitiveRoot χ k) (N : ℕ)
    (Γ : Poly k →ₗ[ℂ] Poly k) (hmv : MoveSupported Γ) (hc : ∀ f, Γ (Tr f) = Tr (Γ f))
    (hinj : ∀ f, InV N χ f → Γ f = 0 → f = 0) [DecidableEq (Idx k N)]
    (s : Finset (Idx k N)) : s.card ≤ (s.biUnion (nbr N)).card := by
  set T := s.biUnion (nbr N) with hT
  let U : Submodule ℂ (Poly k) := Submodule.span ℂ (Set.range (fun Y : T => vv χ Y.1))
  have hkey : ∀ X ∈ s, Γ (vv χ X) ∈ U := fun X hX =>
    Γv_mem hχ Γ hmv hc X T (Finset.subset_biUnion_of_mem (nbr N) hX)
  have hspan : Submodule.span ℂ (Set.range (fun X : s => vv χ X.1)) ≤ Vsub N χ := by
    rw [Submodule.span_le]
    rintro _ ⟨X, rfl⟩
    have := Pχ_mon_mem hχ (rep X.1.1)
    rw [X.1.2.1] at this
    exact this
  have hw : LinearIndependent ℂ (fun X : s => vv χ X.1) :=
    (v_linInd (N := N) χ).comp Subtype.val Subtype.val_injective
  have hΓw : LinearIndependent ℂ (Γ ∘ (fun X : s => vv χ X.1)) := by
    refine hw.map ?_
    rw [Submodule.disjoint_def]
    intro x hx hker
    exact hinj x (mem_Vsub.mp (hspan hx)) (LinearMap.mem_ker.mp hker)
  let w' : s → U := fun X => ⟨Γ (vv χ X.1), hkey X.1 X.2⟩
  have hw' : LinearIndependent ℂ w' := by
    apply LinearIndependent.of_comp U.subtype
    exact hΓw
  haveI : FiniteDimensional ℂ U :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have h1 := hw'.fintype_card_le_finrank
  have h2 : Module.finrank ℂ U ≤ Fintype.card T := finrank_range_le_card _
  simp only [Fintype.card_coe] at h1 h2
  omega

/-- Rotate an arc at the chosen representative to an arc at any specified source. -/
theorem transport_arc {N : ℕ} {X Y : Idx k N} {g : Fin k → ℕ}
    (hg : SameOrbit (rep X.1) g) (he : Y ∈ nbr N X) :
    ∃ i, 1 ≤ g i ∧ SameOrbit (mv g i) (rep Y.1) := by
  obtain ⟨s,rfl⟩ := hg
  obtain ⟨i, hi, hy⟩ := mem_nbr.mp he
  refine ⟨i - s, ?_, ?_⟩
  · simpa only [rot_iterate, sub_add_cancel] using hi
  · rw [mv_iterate, sub_add_cancel]
    apply sameOrbit_trans (sameOrbit_symm ⟨s, rfl⟩)
    exact orb_eq_iff.mp (hy.trans (orb_rep Y.val).symm)

/-- A matching of rotation classes induces a well-defined orbitwise choice
of targets for all gap vectors in the specified degree. -/
theorem cover_of_matching {N : ℕ} (φ : Idx k N → Idx k N) (hinj : Function.Injective φ)
    (he : ∀ X, φ X ∈ nbr N X) : BoxCover k N := by
  classical
  let target (X : Orb k) := if h : good N X then (φ ⟨X,h⟩).val else X
  have tg (X : Idx k N) : target X.val = (φ X).val := by
    simp only [target, dif_pos X.property]
  refine ⟨fun g => rep (target (orb g)), ?_, ?_, ?_⟩
  · intro g hg ha
    let X : Idx k N := ⟨orb g, good_orb hg ha⟩
    change total (rep (target X.val)) = N ∧ Aper (rep (target X.val)) ∧
      ∃ i, 1 ≤ g i ∧ SameOrbit (mv g i) (rep (target X.val))
    rw [tg X]
    exact ⟨(φ X).property.1, (φ X).property.2, transport_arc (rep_orb g) (he X)⟩
  · intro g g' _ _ h
    change SameOrbit (rep (target (orb g))) (rep (target (orb g')))
    rw [orb_eq_iff.mpr h]
    exact sameOrbit_refl _
  · intro g g' hg hg' ha ha' h
    let X : Idx k N := ⟨orb g, good_orb hg ha⟩
    let Y : Idx k N := ⟨orb g', good_orb hg' ha'⟩
    have ht : target X.val = target Y.val := by
      simpa only [orb_rep] using orb_eq_iff.mpr h
    rw [tg X, tg Y] at ht
    exact orb_eq_iff.mp (congrArg Subtype.val (hinj (Subtype.ext ht)))

end Rotation

/-- An injective equivariant move operator on the primitive rotation
eigenspace gives a matching on the aperiodic gap necklaces. -/
theorem boxCover_of_inj {k : ℕ} [NeZero k] {χ : ℂ} (hχ : IsPrimitiveRoot χ k) (N : ℕ)
    (Γ : Poly k →ₗ[ℂ] Poly k) (hmv : MoveSupported Γ) (hc : ∀ f, Γ (Tr f) = Tr (Γ f))
    (hinj : ∀ f, InV N χ f → Γ f = 0 → f = 0) : BoxCover k N := by
  classical
  obtain ⟨φ, hφ, he⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (Rotation.nbr (k := k) N)).mp (Rotation.hall_cond hχ N Γ hmv hc hinj)
  exact Rotation.cover_of_matching φ hφ he

end VT.Uniform

#print axioms VT.Uniform.Rotation.hall_cond
#print axioms VT.Uniform.boxCover_of_inj
