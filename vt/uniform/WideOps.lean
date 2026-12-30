import WideSize
/-! Open boundary hopping on binary words, acting by pullback.
    Positions 0 and n+1 are reservoirs. -/
namespace VT.Wide
open Finset VT.Cross
variable {n : ℕ}

abbrev Amp (n : ℕ) := Vec n → ZMod 2
abbrev Op (n : ℕ) := Module.End (ZMod 2) (Amp n)

def localOp (i : Fin n) (b : Bool) : Op n where
  toFun f x := if x i = b then f (Function.update x i (!b)) else 0
  map_add' f g := by funext x; simp; split <;> simp
  map_smul' a f := by funext x; simp

def site (n i : ℕ) (b : Bool) : Op n :=
  if h : 0 < i ∧ i ≤ n then localOp ⟨i-1,by omega⟩ b else 1

def edge (n i j : ℕ) : Op n := site n i true * site n j false

def T (n d : ℕ) : Op n := ∑ i ∈ range (n+2-d), edge n i (i+d)

theorem T_end (n : ℕ) : T n (n+1) = 1 := by
  simp [T,edge,site,show n+2-(n+1)=1 by omega]

theorem local_apply (i : Fin n) (b : Bool) (f : Amp n) (x : Vec n) :
    localOp i b f x = if x i = b then f (Function.update x i (!b)) else 0 := rfl

theorem local_disjoint {i j : Fin n} (hi : i ≠ j) (a b : Bool) :
    Commute (localOp i a) (localOp j b) := by
  change localOp i a * localOp j b = localOp j b * localOp i a
  apply LinearMap.ext
  intro f
  funext x
  simp only [Module.End.mul_apply,local_apply,Function.update_of_ne hi,
    Function.update_of_ne hi.symm]
  rw [Function.update_comm hi]
  split_ifs <;> rfl

theorem apart {i j : ℕ} (h : i ≠ j) (a b : Bool) :
    Commute (site n i a) (site n j b) := by
  unfold site
  split <;> split
  · exact local_disjoint (by simp [Fin.ext_iff]; omega) a b
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

theorem nil_site {i : ℕ} (h : 0 < i) (hi : i ≤ n) (b : Bool) :
    site n i b * site n i b = 0 := by
  simp only [site,dif_pos (And.intro h hi)]
  ext f x
  simp [Module.End.mul_apply,local_apply]

theorem complementary {i : ℕ} (h : 0 < i) (hi : i ≤ n) :
    site n i false * site n i true + site n i true * site n i false = 1 := by
  simp only [site,dif_pos (And.intro h hi)]
  ext f x
  let j : Fin n := ⟨i-1,by omega⟩
  cases he : x j
  · have h' : Function.update x j false = x := he ▸ Function.update_eq_self j x
    simp [Module.End.mul_apply,local_apply, ← show j = (⟨i-1,by omega⟩ : Fin n) from rfl,he,h']
  · have h' : Function.update x j true = x := he ▸ Function.update_eq_self j x
    simp [Module.End.mul_apply,local_apply, ← show j = (⟨i-1,by omega⟩ : Fin n) from rfl,he,h']

theorem edge_square {i j : ℕ} (h : i < j) (hj : j ≤ n+1) (hlt : j-i < n+1) :
    edge n i j * edge n i j = 0 := by
  unfold edge
  rw [mul_assoc, ← mul_assoc (site n j false), (apart h.ne.symm false true).eq, mul_assoc (site n i true)]
  by_cases hi : i = 0
  · by_cases hj' : j ≤ n
    · rw [nil_site (by omega) hj',mul_zero,mul_zero]
    · omega
  · rw [← mul_assoc, nil_site (by omega) (by omega),zero_mul]

theorem edge_touch {i j k : ℕ} (h : i < j) (h' : j < k) (hk : k ≤ n+1) :
    edge n i j * edge n j k + edge n j k * edge n i j = edge n i k := by
  unfold edge
  let A := site n i true
  let B := site n j false
  let C := site n j true
  let D := site n k false
  have hAC : Commute A C := apart h.ne _ _
  have hAD : Commute A D := apart (by omega) _ _
  have hDB : Commute D B := apart h'.ne.symm _ _
  have hBC : B*C + C*B = 1 := complementary (by omega) (by omega)
  change A*B*(C*D) + C*D*(A*B) = A*D
  rw [← mul_assoc (C*D) A B, ← (hAC.mul_right hAD).eq,mul_assoc A (C*D) B,
    mul_assoc C D B,hDB.eq]
  rw [mul_assoc A B, ← mul_add,← mul_assoc B, ← mul_assoc C,← add_mul,hBC,one_mul]

theorem edge_comm {i j r s : ℕ} (_h : i < j) (_hr : r < s) (_hj : j ≤ n+1)
    (_hs : s ≤ n+1) (hne : j ≠ r) (hne' : s ≠ i) (ha : i ≠ r) (hb : j ≠ s) :
    edge n i j * edge n r s = edge n r s * edge n i j :=
  (((apart ha true true).mul_right (apart hne'.symm true false)).mul_left
    ((apart hne false true).mul_right (apart hb false false))).eq

end VT.Wide
#print axioms VT.Wide.edge_touch
#print axioms VT.Wide.edge_square
#print axioms VT.Wide.edge_comm
