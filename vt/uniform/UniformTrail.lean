import VTGapDefs

/-!
# The generic frequencies select a unique cycle

Let the two lists v,u have identical multiplicities. Think of the pairs
(v_i,u_i) for positive indices as directed edges. The edge of index zero has
been removed, leaving initial vertex u_0 and terminal vertex v_0. If no
nonempty subset of the remaining edges has total displacement zero, there
is a unique way to read them as a directed trail between these vertices,
and that trail has no repeated vertex.
-/

noncomputable section
namespace VT.Uniform
open Finset Finsupp Equiv

variable {w d : ℕ} [NeZero w]

/-- The edge indexed by zero has been removed, so the two multisets
of endpoints become equal after the indicated boundary corrections. -/
private def balanced (L R : Fin w) (v u : Fin d → Fin w) : Prop :=
  single R (1:ℕ) + ∑ i, single (v i) 1 = single L (1:ℕ) + ∑ i, single (u i) 1

/-- Displacement is nonzero on every nonempty subset of edges. -/
private def regularEdges (v u : Fin d → Fin w) : Prop :=
  ∀ S : Finset (Fin d), S.Nonempty → ∑ i ∈ S, v i ≠ ∑ i ∈ S, u i

private theorem outgoing {L R : Fin w} {v u : Fin (d+1) → Fin w}
    (hb : balanced L R v u) (hn : regularEdges v u) :
    ∃ p : Fin (d+1), v p = L := by
  unfold balanced at hb
  have hne : R ≠ L := by
    intro he
    rw [he] at hb
    have he' := congrArg (Finsupp.liftAddHom (multiplesHom (Fin w))) (add_left_cancel hb)
    apply hn univ univ_nonempty
    simpa only [map_sum, liftAddHom_apply_single, multiplesHom_apply, one_smul] using he'
  by_contra! hn'
  have he := congrArg (fun s : Fin w →₀ ℕ => s L) hb
  simp only [Finsupp.add_apply, finsetSum_apply, single_apply, if_neg hne, if_neg (hn' _),
    sum_const_zero, add_zero, ite_true, eq_self] at he
  omega

private def tailIdx (p : Fin (d+1)) (i : Fin d) : Fin (d+1) := swap 0 p i.succ

private theorem tail_sum {M : Type*} [AddCommMonoid M] (f : Fin (d+1) → M)
    (p : Fin (d+1)) : ∑ i, f i = f p + ∑ i, f (tailIdx p i) := by
  conv_lhs => rw [← Equiv.sum_comp (swap 0 p) f, Fin.sum_univ_succ, swap_apply_left]
  rfl

omit [NeZero w] in
private theorem tail_balanced {L R : Fin w} {v u : Fin (d+1) → Fin w}
    (hb : balanced L R v u) {p : Fin (d+1)} (hp : v p = L) :
    balanced (u p) R (v ∘ tailIdx p) (u ∘ tailIdx p) := by
  unfold balanced at hb ⊢
  rw [tail_sum (fun i => single (v i) (1:ℕ)) p, tail_sum (fun i => single (u i) (1:ℕ)) p,
    hp, add_left_comm] at hb
  exact add_left_cancel hb

private theorem tail_regular {v u : Fin (d+1) → Fin w}
    (hn : regularEdges v u) (p : Fin (d+1)) :
    regularEdges (v ∘ tailIdx p) (u ∘ tailIdx p) := by
  have hi : Function.Injective (tailIdx p) := (swap 0 p).injective.comp (Fin.succ_injective d)
  intro S hs he
  apply hn (S.image (tailIdx p)) (hs.image _)
  rw [sum_image hi.injOn, sum_image hi.injOn]
  exact he

private theorem trail_exists (L R : Fin w) (v u : Fin d → Fin w)
    (hb : balanced L R v u) (hn : regularEdges v u) :
    ∃ σ : Perm (Fin d), ∃ b : Fin (d+1) → Fin w,
      R = b (Fin.last d) ∧ L = b 0 ∧
      ∀ i : Fin d, v (σ i) = b i.castSucc ∧ u (σ i) = b i.succ := by
  induction d generalizing L with
  | zero =>
    have he : R = L := by
      apply Finsupp.single_left_injective (show (1:ℕ) ≠ 0 by decide)
      simpa [balanced] using hb
    exact ⟨1, fun _ => L, he, rfl, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨p, hp⟩ := outgoing hb hn
    obtain ⟨τ, c, hR, hL, hc⟩ := ih (u p) (v ∘ tailIdx p) (u ∘ tailIdx p)
      (tail_balanced hb hp) (tail_regular hn p)
    let σ := Perm.decomposeFin.symm (p,τ)
    let b := Fin.cons (α := fun _ => Fin w) L c
    refine ⟨σ, b, ?_, ?_, ?_⟩
    · simpa only [b, Fin.cons_last] using hR
    · exact (Fin.cons_zero (α := fun _ => Fin w) L c).symm
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
    · simp only [σ, b, Perm.decomposeFin_symm_apply_zero, Fin.castSucc_zero,
        Fin.cons_zero, Fin.cons_succ]
      exact ⟨hp, hL⟩
    · simp only [σ, b, Perm.decomposeFin_symm_apply_succ, Fin.castSucc_succ, Fin.cons_succ]
      exact hc j

/-- A repeated vertex would give a contiguous block of zero total displacement. -/
private theorem trail_ne {v u : Fin d → Fin w} (hn : regularEdges v u)
    {σ : Perm (Fin d)} {b : Fin (d+1) → Fin w}
    (ht : ∀ i : Fin d, v (σ i) = b i.castSucc ∧ u (σ i) = b i.succ)
    {x y : Fin (d+1)} (hxy : x.val < y.val) : b x ≠ b y := by
  intro he
  have hx : x.val < d := by omega
  let S := Ico x.val y.val
  let a (i : ℕ) : Fin d := if hi : i < d then ⟨i,hi⟩ else ⟨x.val,hx⟩
  let B (i : ℕ) : Fin w := if hi : i < d+1 then b ⟨i,hi⟩ else 0
  have hlt (i : ℕ) (hi : i ∈ S) : i < d := by
    have := (mem_Ico.mp hi).2
    omega
  have ha (i : ℕ) (hi : i ∈ S) : (a i).val = i := by
    simp only [a, dif_pos (hlt i hi)]
  have hi : Set.InjOn (σ ∘ a) (↑S) := by
    intro i hi j hj heq
    exact (ha i hi).symm.trans ((congrArg Fin.val (σ.injective heq)).trans (ha j hj))
  have hS : S.Nonempty := ⟨x.val, mem_Ico.mpr ⟨le_rfl,hxy⟩⟩
  apply hn (S.image (σ ∘ a)) (hS.image _)
  rw [sum_image hi, sum_image hi]
  symm
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i ∈ S, (B (i+1) - B i) := by
      apply sum_congr rfl
      intro i hi
      have hlt' := hlt i hi
      rw [Function.comp_apply, (ht _).1, (ht _).2]
      simp only [B, a, dif_pos hlt', dif_pos (Nat.succ_lt_succ hlt'),
        dif_pos (Nat.lt_succ_of_lt hlt')]
      rfl
    _ = B y.val - B x.val := sum_Ico_sub B hxy.le
    _ = 0 := by simp only [B, dif_pos x.isLt, dif_pos y.isLt, he, sub_self]

private theorem trail_injective {v u : Fin d → Fin w} (hn : regularEdges v u)
    {σ : Perm (Fin d)} {b : Fin (d+1) → Fin w}
    (ht : ∀ i : Fin d, v (σ i) = b i.castSucc ∧ u (σ i) = b i.succ) :
    Function.Injective b := by
  intro i j he
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact False.elim (trail_ne hn ht hij he)
  · exact Fin.ext hij
  · exact False.elim (trail_ne hn ht hij he.symm)

omit [NeZero w] in
private theorem trail_unique {v u : Fin d → Fin w}
    {σ τ : Perm (Fin d)} {b c : Fin (d+1) → Fin w}
    (hb : Function.Injective b) (h0 : b 0 = c 0)
    (ht : ∀ i : Fin d, v (σ i) = b i.castSucc ∧ u (σ i) = b i.succ)
    (ht' : ∀ i : Fin d, v (τ i) = c i.castSucc ∧ u (τ i) = c i.succ) :
    σ = τ := by
  have hv : Function.Injective v := by
    intro i j he
    obtain ⟨a,rfl⟩ := σ.surjective i
    obtain ⟨z,rfl⟩ := σ.surjective j
    rw [(ht a).1, (ht z).1] at he
    exact congrArg σ ((Fin.castSucc_injective _) (hb he))
  have step (i : Fin d) (he : b i.castSucc = c i.castSucc) : σ i = τ i :=
    hv ((ht i).1.trans (he.trans (ht' i).1.symm))
  have he (i : Fin (d+1)) : b i = c i := by
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      rw [← (ht i).2, ← (ht' i).2, step i ih]
  exact Perm.ext fun i => step i (he _)

/-- Generic balanced lists have exactly one path ordering. -/
theorem unique_trail (v u : Fin (d+1) → Fin w)
    (hb : ∑ i, Finsupp.single (v i) (1:ℕ) = ∑ i, Finsupp.single (u i) 1)
    (hn : ∀ S : Finset (Fin d), S.Nonempty → ∑ i ∈ S, v i.succ ≠ ∑ i ∈ S, u i.succ) :
    ∃! σ : Perm (Fin d), ∃ b : Fin (d+1) → Fin w, Function.Injective b ∧
      v 0 = b (Fin.last d) ∧ u 0 = b 0 ∧
      ∀ i : Fin d, v (σ i).succ = b i.castSucc ∧ u (σ i).succ = b i.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => single (u i) (1:ℕ))] at hb
  let V := fun i : Fin d => v i.succ
  let U := fun i : Fin d => u i.succ
  have hn' : regularEdges V U := hn
  obtain ⟨σ, b, hv, hu, ht⟩ := trail_exists (u 0) (v 0) V U hb hn'
  have hi := trail_injective hn' ht
  refine ⟨σ, ⟨b, hi, hv, hu, ht⟩, ?_⟩
  rintro τ ⟨c, _, _, hu', ht'⟩
  exact (trail_unique (τ := τ) hi (hu.symm.trans hu') ht ht').symm

end VT.Uniform

#print axioms VT.Uniform.unique_trail
