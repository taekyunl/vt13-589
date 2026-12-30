import VTGapDefs

/-! Combining several orders into one nonsingular operator.

The two-sided scaling uses a parameter squared so that we only need natural
powers. The scaled matrix is defined directly at zero, without division.
-/
noncomputable section
namespace VT.Uniform
open Finset Filter
open scoped Topology

variable {ι : Type*}

private def exponent (K h : ℕ) : ℕ := 2 ^ K - 2 ^ (K - h)

private theorem exponent_lt {K i j h : ℕ} (hh : h ≤ K) (hij : min i j < h) :
    exponent K i + exponent K j < 2 * exponent K h := by
  have hb (r : ℕ) : 2 ^ (K - r) ≤ (2 : ℕ) ^ K :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le K r)
  have ha (r : ℕ) (hr : r < h) : 2 ^ (K - h) * 2 ≤ (2 : ℕ) ^ (K - r) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hi := hb i
  have hj := hb j
  have hh' := hb h
  have hip : 0 < (2 : ℕ) ^ (K - i) := by positivity
  have hjp : 0 < (2 : ℕ) ^ (K - j) := by positivity
  unfold exponent
  rcases min_lt_iff.mp hij with hl | hr
  · have := ha i hl
    omega
  · have := ha j hr
    omega

/-- A finite collection of diagonal entries can be made simultaneously
nonzero in a subspace if each can be made nonzero separately. -/
theorem simultaneous_diagonal (S : Submodule ℂ (Matrix ι ι ℂ)) (I : Finset ι)
    (h : ∀ i ∈ I, ∃ A ∈ S, A i i ≠ 0) :
    ∃ M ∈ S, ∀ i ∈ I, M i i ≠ 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0, S.zero_mem, by simp⟩
  | @insert i I _ ih =>
    obtain ⟨A,hA,hAi⟩ := h i (mem_insert_self _ _)
    obtain ⟨B,hB,hBI⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨c,hc⟩ := ((insert i I).image (fun j => -B j j / A j j)).exists_notMem
    refine ⟨B + c • A, S.add_mem hB (S.smul_mem _ hA), ?_⟩
    intro j hj he
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he
    by_cases ha : A j j = 0
    · rw [ha, mul_zero, add_zero] at he
      rcases mem_insert.mp hj with rfl | hj'
      · exact hAi ha
      · exact hBI j hj' he
    · apply hc
      exact mem_image.mpr ⟨j, hj, ((eq_div_iff ha).mpr (by linear_combination he)).symm⟩

variable [Fintype ι] [DecidableEq ι]

/-- A complex matrix family with nonzero diagonal witnesses and lower-order
off-diagonal vanishing admits an invertible linear combination. -/
theorem levels_nonsingular (K : ℕ) (ℓ : ι → ℕ) (G : ℕ → Matrix ι ι ℂ)
    (hl : ∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ K)
    (hdiag : ∀ i, G (ℓ i) i i ≠ 0)
    (hlow : ∀ i h, 1 ≤ h → h < ℓ i → G h i i = 0)
    (hoff : ∀ i j, i ≠ j → ∀ h, 1 ≤ h → h ≤ min (ℓ i) (ℓ j) → G h i j = 0) :
    ∃ z : ℕ → ℂ, (∑ h ∈ Icc 1 K, z h • G h).det ≠ 0 := by
  let e := exponent K
  let d (i j : ι) (h : ℕ) := 2 * e h - (e (ℓ i) + e (ℓ j))
  let B (t : ℂ) : Matrix ι ι ℂ := Matrix.of fun i j =>
    ∑ h ∈ Icc 1 K, t ^ d i j h * G h i j
  have key (i j : ι) (h : ℕ) (hh : h ∈ Icc 1 K) (hg : G h i j ≠ 0) :
      (i = j ∧ h = ℓ i) ∨ e (ℓ i) + e (ℓ j) < 2 * e h := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hh
    by_cases hij : i = j
    · subst j
      rcases lt_trichotomy h (ℓ i) with hlt | he | hgt
      · exact (hg (hlow i h ha hlt)).elim
      · exact Or.inl ⟨rfl, he⟩
      · exact Or.inr (exponent_lt hb (by simpa using hgt))
    · exact Or.inr (exponent_lt hb (lt_of_not_ge (fun hle => hg (hoff i j hij h ha hle))))
  have base : B 0 = Matrix.diagonal (fun i => G (ℓ i) i i) := by
    ext i j
    simp only [B, Matrix.of_apply]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, sum_eq_single_of_mem (ℓ i) (mem_Icc.mpr (hl i))]
      · simp [d, two_mul]
      · intro h hh hn
        by_cases hg : G h i i = 0
        · rw [hg,mul_zero]
        have ht := (key i i h hh hg).resolve_left (fun h => hn h.2)
        rw [zero_pow (show d i i h ≠ 0 from Nat.sub_ne_zero_of_lt ht), zero_mul]
    · rw [Matrix.diagonal_apply_ne _ hij]
      refine sum_eq_zero fun h hh => ?_
      by_cases hg : G h i j = 0
      · rw [hg,mul_zero]
      have ht := (key i j h hh hg).resolve_left (fun h => hij h.1)
      rw [zero_pow (show d i j h ≠ 0 from Nat.sub_ne_zero_of_lt ht), zero_mul]
  have hbase : (B 0).det ≠ 0 := by
    rw [base, Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  have hcont : Continuous B := by
    apply continuous_matrix
    intro i j
    simp only [B, Matrix.of_apply]
    exact continuous_finsetSum _ (fun _ _ => (continuous_id.pow _).mul continuous_const)
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (B t).det ≠ 0 :=
    (hcont.matrix_det.continuousAt.eventually_ne hbase).filter_mono nhdsWithin_le_nhds
  have he' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (he.and he').exists
  let v (i : ι) := t ^ e (ℓ i)
  let D := Matrix.diagonal v
  have hd : D.det ≠ 0 := by
    rw [show D = Matrix.diagonal v from rfl, Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ ht')
  refine ⟨fun h => t ^ (2 * e h), ?_⟩
  have factor : (∑ h ∈ Icc 1 K, t ^ (2 * e h) • G h) = D * B t * D := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, v, B, Matrix.of_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun h hh => ?_
    by_cases hg : G h i j = 0
    · simp [hg]
    have hle : e (ℓ i) + e (ℓ j) ≤ 2 * e h := by
      rcases key i j h hh hg with ⟨rfl, rfl⟩ | hlt
      · omega
      · exact hlt.le
    have hw : 2 * e h = d i j h + (e (ℓ i) + e (ℓ j)) := (Nat.sub_add_cancel hle).symm
    rw [hw, pow_add, pow_add]
    ring
  rw [factor, Matrix.det_mul, Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hd ht) hd

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix entry which vanishes on generators vanishes on the entire span. -/
theorem span_entry_zero (i j : ι) {S : Set (Matrix ι ι ℂ)} {A : Matrix ι ι ℂ}
    (h : ∀ B ∈ S, B i j = 0) (hA : A ∈ Submodule.span ℂ S) : A i j = 0 := by
  induction hA using Submodule.span_induction with
  | mem B hB => exact h B hB
  | zero => rfl
  | add B C _ _ hb hc => simp [Matrix.add_apply, hb, hc]
  | smul c B _ hb => simp [Matrix.smul_apply, hb]

/-- The index `k i` can be the covering number for each mode `i`. We only
need some witness by that order. Earlier orders need not vanish on the
diagonal. The least successful orders and the linear combination are chosen
inside the proof. -/
theorem cover_nonsingular (k : ι → ℕ) (S : ℕ → Set (Matrix ι ι ℂ))
    (hw : ∀ i, ∃ h, 1 ≤ h ∧ h ≤ k i ∧ ∃ A ∈ S h, A i i ≠ 0)
    (hoff : ∀ i j, i ≠ j → ∀ h, 1 ≤ h → h ≤ min (k i) (k j) → ∀ A ∈ S h, A i j = 0) :
    ∃ M ∈ Submodule.span ℂ (⋃ h, S h), M.det ≠ 0 := by
  classical
  let ℓ (i : ι) := Nat.find (hw i)
  have spec (i : ι) : 1 ≤ ℓ i ∧ ℓ i ≤ k i ∧ ∃ A ∈ S (ℓ i), A i i ≠ 0 :=
    Nat.find_spec (hw i)
  let K := univ.sup ℓ
  have hl (i : ι) : 1 ≤ ℓ i ∧ ℓ i ≤ K := ⟨(spec i).1, le_sup (mem_univ i)⟩
  let T (h : ℕ) := Submodule.span ℂ (S h)
  let I (h : ℕ) := univ.filter (fun i => ℓ i = h)
  have ww (h : ℕ) (i : ι) (hi : i ∈ I h) : ∃ A ∈ T h, A i i ≠ 0 := by
    rw [← (mem_filter.mp hi).2]
    obtain ⟨A,hA,ha⟩ := (spec i).2.2
    exact ⟨A, Submodule.subset_span hA, ha⟩
  choose G hG hGI using fun h => simultaneous_diagonal (T h) (I h) (ww h)
  have diag (i : ι) : G (ℓ i) i i ≠ 0 := hGI _ _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have low (i : ι) (h : ℕ) (ha : 1 ≤ h) (hb : h < ℓ i) : G h i i = 0 := by
    refine span_entry_zero i i ?_ (hG h)
    intro B hB
    by_contra he
    exact Nat.find_min (hw i) hb ⟨ha, hb.le.trans (spec i).2.1, B, hB, he⟩
  have off (i j : ι) (hne : i ≠ j) (h : ℕ) (ha : 1 ≤ h) (hb : h ≤ min (ℓ i) (ℓ j)) :
      G h i j = 0 := by
    have hb' := hb.trans (min_le_min (spec i).2.1 (spec j).2.1)
    exact span_entry_zero i j (hoff i j hne h ha hb') (hG h)
  obtain ⟨z,hz⟩ := levels_nonsingular K ℓ G hl diag low off
  refine ⟨_, ?_, hz⟩
  refine Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ (z h) ?_
  exact Submodule.span_mono (Set.subset_iUnion S h) (hG h)

end VT.Uniform

#print axioms VT.Uniform.simultaneous_diagonal
#print axioms VT.Uniform.levels_nonsingular
#print axioms VT.Uniform.cover_nonsingular
