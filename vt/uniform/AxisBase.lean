import LightData
import Next13Bound
namespace VT.Axis
open Del Finset VT.Rounded

abbrev Groups := ℕ → List ℕ × ℕ

def groupCharge (x : Word) (g : List ℕ × ℕ) : ℕ :=
  if bits x ∈ g.1 then g.2 else 0

def readGroups (G : Groups) (x : Word) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t+1, k, ix =>
    let i := ix % 1024
    if 0 < i ∧ i ≤ k then
      groupCharge x (G (i-1)) + readGroups G x t (i-1) (ix / 1024)
    else 0

theorem read_le (G : Groups) (x : Word) (t k ix : ℕ) :
    readGroups G x t k ix ≤ ∑ i ∈ range k, groupCharge x (G i) := by
  induction t generalizing k ix with
  | zero => simp [readGroups]
  | succ t ih =>
    rw [readGroups]
    split
    · rename_i h
      refine le_trans ?_ (sum_le_sum_of_subset (f := fun i => groupCharge x (G i))
        (range_mono (show ix % 1024 - 1 + 1 ≤ k by omega)))
      rw [sum_range_succ,add_comm]
      exact Nat.add_le_add (ih _ _) le_rfl
    · exact Nat.zero_le _

def groupCap (G : Groups) : ℕ → ℕ
  | 0 => 0
  | k+1 => groupCap G k + (G k).2

def mass (a b : ℕ) (x : Word) := a + if score x % 14 = 0 then b else 0

def check (p : Word → ℕ) (R : ℕ → Row) (k : ℕ) (u : Word → ℕ)
    (G : Groups) (g : ℕ) (v : Word → ℕ) (a b : ℕ) (x : Word) : ℕ :=
  if mass a b x ≤ pay p x + sparse R x 64 k (u x) + readGroups G x 64 g (v x)
    then 0 else 1

theorem massSum {C : Finset Word} (L : C ⊆ words Bool 13) (a b : ℕ) :
    ∑ x ∈ C, mass a b x = C.card * a + (C ∩ zero 13).card * b := by
  have he : C.filter (fun x => score x % 14 = 0) = C ∩ zero 13 := by
    ext x
    rw [mem_filter,mem_inter,mem_zero]
    exact ⟨fun ⟨hx,h⟩ => ⟨hx,mem_words.mp (L hx),h⟩, fun ⟨hx,_,h⟩ => ⟨hx,h⟩⟩
  unfold mass
  rw [sum_add_distrib, ← sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul]

def Good (G : Groups) (g : ℕ) : Prop :=
  ∀ C : Finset Word, C ⊆ words Bool 13 → Correct C → ∀ v : Word → ℕ,
    ∑ x ∈ C, readGroups G x 64 g (v x) ≤ groupCap G g

theorem bound (p : Word → ℕ) (q : ℕ → ℕ × ℕ) (s : ℕ → List ℕ)
    (k : ℕ) (u : Word → ℕ) (G : Groups) (g : ℕ) (v : Word → ℕ) (a b B : ℕ)
    (ver : cube 13 (check p (Fan13.Support.getRow q) k u G g v a b) = 0)
    (valid : Fan13.Support.checked q s k = true)
    (cost : cube 12 p + Fan13.Support.total q s k + groupCap G g = B)
    (gg : Good G g) {C : Finset Word} (L : C ⊆ words Bool 13) (H : Correct C) :
    C.card * a + (C ∩ zero 13).card * b ≤ B := by
  let R := Fan13.Support.getRow q
  rw [cube_eq] at ver cost
  have ok (x : Word) (hx : x ∈ C) :
      mass a b x ≤ pay p x + sparse R x 64 k (u x) + readGroups G x 64 g (v x) := by
    have hh := (single_le_sum (f := check p R k u G g v a b)
      (fun _ _ => Nat.zero_le _) (L hx)).trans ver.le
    unfold check at hh
    split at hh <;> omega
  have ht := sum_le_sum ok
  rw [massSum L,sum_add_distrib,sum_add_distrib] at ht
  have hp := partition_outputs L H p
  simp_rw [← pay_eq] at hp
  have hs := (sparse_total L H R 64 k u).trans (Fan13.Support.upper q s _ valid)
  have hc := gg C L H v
  omega
end VT.Axis
#print axioms VT.Axis.bound
