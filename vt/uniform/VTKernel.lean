import VTDiag
import VTRank

/-! The kernel bound (Proposition 7.8, tuple form). For a suitable weight
W = 1 + τ Σ_x l_x W_x, an alternating function supported on one grade c,
killed by the weighted move operator and with vanishing Fourier values at
the periodic compatible representatives, is zero. The weight depends only
on m, w, c and θ. -/
noncomputable section
namespace VT.Comp
open Finset VT.Grade Equiv Fin.CommRing

variable {m w : ℕ} [NeZero m] {θ : ℂ}

/-- Labels of the weights: one-site weights by r, two-site weights by (r₂, r₃). -/
abbrev Idx (m : ℕ) := Fin m ⊕ (Fin m × Fin m)

def Widx : Idx m → Fin w → (Fin w → Fin m) → ℂ
  | .inl r => w1 r
  | .inr p => w2 p.1 p.2

def bb (w : ℕ) (θ : ℂ) (c : ℕ) : Idx m → Finset (Fin m) → Finset (Fin m) → ℂ
  | .inl r => bw1 w θ c r
  | .inr p => bw2 w θ c p.1 p.2

theorem Widx_cov (x : Idx m) : Covariant (Widx (w := w) x) := by
  rcases x with r | ⟨r₂, r₃⟩
  · exact w1_cov r
  · exact w2_cov r₂ r₃

/-- The total weight 1 + τ Σ_x l_x W_x. -/
def Wtot (τ : ℂ) (l : Idx m → ℂ) : Fin w → (Fin w → Fin m) → ℂ :=
  fun i t => 1 + τ * ∑ x, l x * Widx x i t

theorem Wtot_cov (τ : ℂ) (l : Idx m → ℂ) : Covariant (Wtot (w := w) τ l) := by
  intro i t σ
  simp only [Wtot]
  congr 2
  exact sum_congr rfl fun x _ => by rw [Widx_cov x i t σ]

theorem wop_Wtot (τ : ℂ) (l : Idx m → ℂ) (g : (Fin w → Fin m) → ℂ) :
    wop (Wtot τ l) g =
      fun t => wop (fun _ _ => (1 : ℂ)) g t + τ * ∑ x, l x * wop (Widx x) g t := by
  funext t
  unfold wop Wtot
  simp only [add_mul, one_mul, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
  congr 1
  exact sum_comm

theorem ft_Wtot (hθ : θ ^ m = 1) (τ : ℂ) (l : Idx m → ℂ) (g : (Fin w → Fin m) → ℂ)
    (κ : Fin w → Fin m) :
    ft θ (wop (Wtot τ l) g) κ =
      (∑ i, (θ ^ (κ i).val)⁻¹) * ft θ g κ + τ * ∑ x, l x * ft θ (wop (Widx x) g) κ := by
  rw [wop_Wtot, ft_add, ft_smul, ft_sum, ft_move hθ]
  congr 2
  exact sum_congr rfl fun x _ => ft_smul _ _ _

theorem swap_sum3 {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] (s : Finset ι)
    (f : α → β → γ → ι → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ K ∈ s, f a b c K = ∑ K ∈ s, ∑ a, ∑ b, ∑ c, f a b c K := by
  calc ∑ a, ∑ b, ∑ c, ∑ K ∈ s, f a b c K = ∑ a, ∑ b, ∑ K ∈ s, ∑ c, f a b c K :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ a, ∑ K ∈ s, ∑ b, ∑ c, f a b c K := sum_congr rfl fun a _ => sum_comm
    _ = ∑ K ∈ s, ∑ a, ∑ b, ∑ c, f a b c K := sum_comm

theorem swap_sum5 {α β γ δ ε ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (s : Finset ι) (f : α → β → γ → δ → ε → ι → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ K ∈ s, f a b c d e K =
      ∑ K ∈ s, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e K := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ K ∈ s, f a b c d e K
      = ∑ a, ∑ b, ∑ c, ∑ d, ∑ K ∈ s, ∑ e, f a b c d e K :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
          sum_congr rfl fun d _ => sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ K ∈ s, ∑ d, ∑ e, f a b c d e K :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_comm
    _ = ∑ a, ∑ b, ∑ K ∈ s, ∑ c, ∑ d, ∑ e, f a b c d e K :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ a, ∑ K ∈ s, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e K := sum_congr rfl fun a _ => sum_comm
    _ = ∑ K ∈ s, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e K := sum_comm

theorem expand3 {α β γ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] (s : Finset ι)
    (P Q : α → β → γ → ℂ) (R : α → β → γ → ι → ℂ) (x : ι → ℂ) :
    ∑ a, ∑ b, ∑ c, P a b c * (Q a b c * ∑ K ∈ s, R a b c K * x K) =
      ∑ K ∈ s, (∑ a, ∑ b, ∑ c, P a b c * (Q a b c * R a b c K)) * x K := by
  simp only [mul_sum, sum_mul]
  rw [swap_sum3]
  exact sum_congr rfl fun K _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => by ring

theorem expand5 {α β γ δ ε ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (s : Finset ι) (P Q : α → β → γ → δ → ε → ℂ) (R : α → β → γ → δ → ε → ι → ℂ)
    (x : ι → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, P a b c d e * (Q a b c d e * ∑ K ∈ s, R a b c d e K * x K) =
      ∑ K ∈ s, (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, P a b c d e * (Q a b c d e * R a b c d e K)) * x K := by
  simp only [mul_sum, sum_mul]
  rw [swap_sum5]
  exact sum_congr rfl fun K _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring

/-- The equation at K' of a weighted operator, in terms of the values at
the aperiodic representatives. -/
theorem ft_Widx (hθ : IsPrimitiveRoot θ m) {c : ℕ} (g : (Fin w → Fin m) → ℂ)
    (halt : ∀ t (σ : Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t)
    (hgr : ∀ t, g t ≠ 0 → (∑ i, (t i).val) ≡ c [MOD m])
    (hper : ∀ K ∈ reps m w, Periodic K → ft θ g (sortedTupleC w K) = 0)
    [DecidablePred (Periodic (m := m))] (x : Idx m) (K' : Finset (Fin m)) :
    ft θ (wop (Widx x) g) (sortedTupleC w K') =
      ∑ K ∈ (reps m w).filter (fun K => ¬ Periodic K),
        bb w θ c x K' K * ft θ g (sortedTupleC w K) := by
  have hE := ft_expand hθ g halt hgr hper
  rcases x with r | ⟨r₂, r₃⟩
  · show ft θ (wop (w1 r) g) (sortedTupleC w K') =
      ∑ K ∈ (reps m w).filter (fun K => ¬ Periodic K),
        bw1 w θ c r K' K * ft θ g (sortedTupleC w K)
    rw [ft_w1 hθ]
    have h1 : ∀ i j ℓ, ft θ g (sortedTupleC w K' + eta1 i j ℓ) =
        ∑ K ∈ (reps m w).filter (fun K => ¬ Periodic K),
          Xi θ c K (sortedTupleC w K' + eta1 i j ℓ) * ft θ g (sortedTupleC w K) :=
      fun i j ℓ => hE _
    simp_rw [h1]
    exact expand3 _ _ _ _ _
  · show ft θ (wop (w2 r₂ r₃) g) (sortedTupleC w K') =
      ∑ K ∈ (reps m w).filter (fun K => ¬ Periodic K),
        bw2 w θ c r₂ r₃ K' K * ft θ g (sortedTupleC w K)
    rw [ft_w2 hθ]
    have h1 : ∀ i j k ℓ₁ ℓ₂, ft θ g (sortedTupleC w K' + eta2 i j k ℓ₁ ℓ₂) =
        ∑ K ∈ (reps m w).filter (fun K => ¬ Periodic K),
          Xi θ c K (sortedTupleC w K' + eta2 i j k ℓ₁ ℓ₂) * ft θ g (sortedTupleC w K) :=
      fun i j k ℓ₁ ℓ₂ => hE _
    simp_rw [h1]
    exact expand5 _ _ _ _ _

theorem sum_inv_MM (hθ : θ ^ m = 1) (κ : Fin w → Fin m) :
    ∑ i, (θ ^ (κ i).val)⁻¹ = MM θ κ (-1) := by
  unfold MM
  refine sum_congr rfl fun i _ => ?_
  rw [neg_one_mul, ee_neg hθ]
  rfl

/-- Proposition 7.8. -/
theorem kernel_bound (hθ : IsPrimitiveRoot θ m) (ho : Odd w) (c : ℕ)
    (h3 : ∀ K : Finset (Fin m), mu θ K 1 = 0 → ¬ Periodic K →
      ∃ j₁ j₂ : ℕ, mu θ K j₁ * mu θ K j₂ * mu θ K (j₁ + j₂ + 1) ≠ 0) :
    ∃ W : Fin w → (Fin w → Fin m) → ℂ, Covariant W ∧
      ∀ g : (Fin w → Fin m) → ℂ,
        (∀ t (σ : Perm (Fin w)), g (t ∘ σ) = ((σ.sign : ℤ) : ℂ) * g t) →
        (∀ t, g t ≠ 0 → (∑ i, (t i).val) ≡ c [MOD m]) →
        (∀ t, wop W g t = 0) →
        (∀ K ∈ reps m w, Periodic K → Compat K c → ft θ g (sortedTupleC w K) = 0) →
        g = 0 := by
  classical
  haveI hdp : DecidablePred (Periodic (m := m)) := fun K => Classical.propDecidable _
  have hθ1 := hθ.pow_eq_one
  set AP := (reps m w).filter (fun K => ¬ Periodic K) with hAP
  have hgen : ∀ K : {K : AP // mu θ K.1 1 = 0}, ∃ x : Idx m, bb w θ c x K.1.1 K.1.1 ≠ 0 := by
    rintro ⟨⟨K, hK⟩, hv⟩
    have hK' := mem_filter.mp hK
    rcases diag_exists hθ (c := c) (mem_reps.mp hK'.1).1 hK'.2 hv (h3 K hv hK'.2) with
      ⟨r, hr⟩ | ⟨r₂, r₃, hr⟩
    · exact ⟨.inl r, hr⟩
    · exact ⟨.inr (r₂, r₃), hr⟩
  obtain ⟨l, hl⟩ := exists_generic (fun (K : {K : AP // mu θ K.1 1 = 0}) (x : Idx m) =>
    bb w θ c x K.1.1 K.1.1) hgen
  let A : Matrix AP AP ℂ := fun K' K =>
    if K' = K then ∑ i, (θ ^ (sortedTupleC w K'.1 i).val)⁻¹ else 0
  let B : Matrix AP AP ℂ := fun K' K => ∑ x, l x * bb w θ c x K'.1 K.1
  have hAkk : ∀ K : AP, A K K = 0 ↔ mu θ K.1 1 = 0 := by
    intro K
    have hKc := (mem_reps.mp (mem_filter.mp K.2).1).1
    have e : A K K = ∑ i, (θ ^ (sortedTupleC w K.1 i).val)⁻¹ := if_pos rfl
    rw [e, sum_inv_MM hθ1, MM_neg_eq_zero hθ, MM_one hθ1 hKc]
  have hbb_off : ∀ (x : Idx m) (K' K : AP), mu θ K'.1 1 = 0 → mu θ K.1 1 = 0 → K' ≠ K →
      bb w θ c x K'.1 K.1 = 0 := by
    intro x K' K hZ' hZ hne
    have hK := (mem_filter.mp K.2).1
    have hK' := (mem_filter.mp K'.2).1
    have hne' : K.1 ≠ K'.1 := fun h => hne (Subtype.ext h.symm)
    rcases x with r | ⟨r₂, r₃⟩
    · exact bw1_off hθ hK hK' hne' hZ hZ' r
    · exact bw2_off hθ hK hK' hne' hZ hZ' r₂ r₃
  obtain ⟨τ, hτ⟩ := exists_good_tau A B (fun K => mu θ K.1 1 = 0)
    (fun K' K h => if_neg h)
    (fun K hK => fun h0 => hK ((hAkk K).mp h0))
    (fun K hK => (hAkk K).mpr hK)
    (fun K' K hZ' hZ hne => sum_eq_zero fun x _ => by rw [hbb_off x K' K hZ' hZ hne, mul_zero])
    (fun K hZ => hl ⟨K, hZ⟩)
  refine ⟨Wtot τ l, Wtot_cov τ l, ?_⟩
  intro g halt hgr hW hper
  have hperAll : ∀ K ∈ reps m w, Periodic K → ft θ g (sortedTupleC w K) = 0 := by
    intro K hK hp
    by_cases hc : Compat K c
    · exact hper K hK hp hc
    · exact ft_rep_noncompat hθ ho g halt hgr (mem_reps.mp hK).1 hc
  let v : AP → ℂ := fun K => ft θ g (sortedTupleC w K.1)
  have hMv : Matrix.mulVec (A + τ • B) v = 0 := by
    funext K'
    have h0 : ft θ (wop (Wtot τ l) g) (sortedTupleC w K'.1) = 0 := by
      have : wop (Wtot τ l) g = 0 := funext hW
      rw [this]
      simp [ft]
    rw [ft_Wtot hθ1] at h0
    simp_rw [ft_Widx hθ g halt hgr hperAll] at h0
    have e1 : Matrix.mulVec (A + τ • B) v K' =
        (∑ i, (θ ^ (sortedTupleC w K'.1 i).val)⁻¹) * ft θ g (sortedTupleC w K'.1) +
          τ * ∑ K : AP, B K' K * v K := by
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        add_mul, sum_add_distrib, mul_sum, mul_assoc]
      congr 1
      rw [sum_eq_single K']
      · simp [A, v]
      · intro K _ hK
        simp [A, Ne.symm hK]
      · simp
    have e2 : ∑ K : AP, B K' K * v K =
        ∑ x, l x * ∑ K ∈ AP, bb w θ c x K'.1 K * ft θ g (sortedTupleC w K) := by
      simp only [B, v, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_coe_sort AP]
      exact sum_congr rfl fun K _ => by ring
    rw [Pi.zero_apply, e1, e2]
    exact h0
  have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hτ hMv
  apply ft_zero_of_reps hθ g halt hgr
  intro K hK
  by_cases hp : Periodic K
  · exact hperAll K hK hp
  · exact congrFun hv0 ⟨K, mem_filter.mpr ⟨hK, hp⟩⟩

end VT.Comp

#print axioms VT.Comp.kernel_bound
