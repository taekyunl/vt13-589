import UniformTrail
import UniformExpand

/-! Generic mode pairs have exactly one path parametrization. This
identifies their contribution in the operator diagonal and the path sum,
including the multiplicity factors from differentiation. -/
noncomputable section
namespace VT.Uniform
open Finset Equiv
open scoped Classical

variable {w d : ℕ} [NeZero w]

/-- For a balanced generic pair, the derivative labels are distinct, and
a path with the prescribed endpoint lists exists. -/
theorem path_of_generic {v u : Word w (d+1)} (hh : hist u = hist v) (hg : generic v u) :
    ∃ σ : Perm (Fin d), ∃ b : Word w (d+1), Function.Injective b ∧
      pathU σ b = u ∧ pathV σ b = v := by
  obtain ⟨σ,⟨b,hb,hv,hu,he⟩,_⟩ := unique_trail v u hh.symm hg
  refine ⟨σ,b,hb,?_,?_⟩
  · funext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
    · exact hu.symm
    · obtain ⟨i,rfl⟩ := σ.surjective j
      rw [pathU_succ, (he i).2]
  · funext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
    · exact hv.symm
    · obtain ⟨i,rfl⟩ := σ.surjective j
      rw [pathV_succ, (he i).1]

/-- Any parametrization of a generic pair has distinct modes. -/
theorem generic_path_inj {σ : Perm (Fin d)} {b : Word w (d+1)}
    (hg : generic (pathV σ b) (pathU σ b)) : Function.Injective b := by
  obtain ⟨τ,c,hc,_,hv⟩ := path_of_generic (path_hist σ b) hg
  have hinj := pathV_inj τ hc
  rw [hv] at hinj
  intro i j he
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩ | rfl
  · rw [← pathV_succ σ b i, ← pathV_succ σ b j] at he
    exact congrArg Fin.castSucc (σ.injective (Fin.succ_injective _ (hinj he)))
  · rw [← pathV_succ σ b i, ← pathV_zero σ b] at he
    exact False.elim (Fin.succ_ne_zero _ (hinj he))
  · rw [← pathV_zero σ b, ← pathV_succ σ b j] at he
    exact False.elim (Fin.succ_ne_zero _ (hinj he.symm))
  · rfl

theorem generic_path_unique {σ τ : Perm (Fin d)} {b c : Word w (d+1)}
    (hg : generic (pathV σ b) (pathU σ b))
    (hu : pathU σ b = pathU τ c) (hv : pathV σ b = pathV τ c) :
    σ = τ ∧ b = c := by
  have hg' : generic (pathV τ c) (pathU τ c) := by rwa [← hu, ← hv]
  have ht := unique_trail _ _ (path_hist σ b).symm hg
  have he : σ = τ := by
    refine ht.unique ⟨b,generic_path_inj hg,pathV_zero σ b,pathU_zero σ b,
      fun i => ⟨pathV_succ σ b i,pathU_succ σ b i⟩⟩ ?_
    rw [hu, hv]
    exact ⟨c,generic_path_inj hg',pathV_zero τ c,pathU_zero τ c,
      fun i => ⟨pathV_succ τ c i,pathU_succ τ c i⟩⟩
  subst τ
  refine ⟨rfl,?_⟩
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
  · exact congrFun hu 0
  · simpa only [pathU_succ] using congrFun hu (σ i).succ

/-- At every generic mode pair the path expansion and the diagonal
expansion agree. The factor F can be any function of the two lists. -/
theorem generic_reindex_aux (a : ExpVec w) (F : Word w (d+1) → Word w (d+1) → ℂ) :
    (∑ σ : Perm (Fin d), ∑ b : Word w (d+1),
      if generic (pathV σ b) (pathU σ b) then
        F (pathU σ b) (pathV σ b) * ∏ i, (a (b i) : ℂ) else 0) =
    ∑ u : Word w (d+1), ∑ v : Word w (d+1),
      if generic v u then F u v * entry a a u v else 0 := by
  let P := Perm (Fin d) × Word w (d+1)
  let Q := Word w (d+1) × Word w (d+1)
  let m (p : P) : Q := (pathU p.1 p.2, pathV p.1 p.2)
  let f (p : P) : ℂ := if generic (m p).2 (m p).1 then
    F (m p).1 (m p).2 * ∏ i, (a (p.2 i) : ℂ) else 0
  let g (q : Q) : ℂ := if generic q.2 q.1 then F q.1 q.2 * entry a a q.1 q.2 else 0
  have good (p : P) (h : f p ≠ 0) : generic (pathV p.1 p.2) (pathU p.1 p.2) := by
    by_contra he
    exact h (if_neg he)
  have val (p : P) : f p = g (m p) := by
    by_cases hg : generic (pathV p.1 p.2) (pathU p.1 p.2)
    · simp only [f,g,m,if_pos hg,path_entry p.1 (generic_path_inj hg)]
    · simp only [f,g,m,if_neg hg]
  suffices (∑ p : P, f p) = ∑ q : Q, g q by
    rw [Fintype.sum_prod_type f, Fintype.sum_prod_type g] at this
    exact this
  apply sum_bij_ne_zero (fun p _ _ => m p)
  · exact fun _ _ _ => mem_univ _
  · intro p _ hp q _ _ he
    have h := generic_path_unique (good p hp) (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact Prod.ext h.1 h.2
  · rintro ⟨u,v⟩ _ h
    have hg : generic v u := by
      by_contra he
      exact h (if_neg he)
    have hn : entry a a u v ≠ 0 := by
      simp only [g,if_pos hg] at h
      exact right_ne_zero_of_mul h
    have hh := add_left_cancel (entry_balanced a a u v hn)
    obtain ⟨σ,b,_,hu,hv⟩ := path_of_generic hh hg
    have he : m (σ,b) = (u,v) := Prod.ext hu hv
    exact ⟨(σ,b),mem_univ _,by rw [val,he]; exact h,he⟩
  · exact fun p _ _ => val p

theorem generic_reindex (ζ : ℂ) (a : ExpVec w) (x : Word w d) :
    (∑ σ : Perm (Fin d), ∑ b : Word w (d+1),
      if generic (pathV σ b) (pathU σ b) then
        ch ζ (phase x (pathU σ b) (pathV σ b)) * ∏ i, (a (b i) : ℂ) else 0) =
    ∑ u : Word w (d+1), ∑ v : Word w (d+1),
      if generic v u then ch ζ (phase x u v) * entry a a u v else 0 :=
  generic_reindex_aux a (fun u v => ch ζ (phase x u v))

end VT.Uniform

#print axioms VT.Uniform.generic_reindex
