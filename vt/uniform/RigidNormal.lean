import RigidPairs

/-! Normalization by shrinking binary deletion sets at length thirteen.
The fixed integers use the least significant bit as the first coordinate. -/
namespace VT.Normal13
open Del Finset VT.Residual
set_option maxRecDepth 16384
set_option maxHeartbeats 50000000

def forbidden : Finset ℕ :=
  {5,11,23,5120,6656,7424,8186,8180,8168,3071,1535,767}

def singles : Finset ℕ :=
  {1,2,4,8,16,32,64,128,256,512,1024,2048,4096,
   8190,8189,8187,8183,8175,8159,8127,8063,7935,7679,7167,6143,4095}

def bad := forbidden ∪ singles

def target (k : ℕ) : ℕ :=
  match k with
  | 5 => 3
  | 11 => 7
  | 23 => 15
  | 5120 => 6144
  | 6656 => 7168
  | 7424 => 7680
  | 8186 => 8188
  | 8180 => 8184
  | 8168 => 8176
  | 3071 => 2047
  | 1535 => 1023
  | 767 => 511
  | _ => if k ≤ 4096 ∧ k ≠ 4095 then 0 else 8191

def shrink (x : Word) := if bits x ∈ bad then word13 (target (bits x)) else x

def flat (b : Bool) : Word := List.replicate 12 b
def constant (b : Bool) : Word := List.replicate 13 b

theorem table :
    bad.card = 38 ∧
    ∀ k ∈ bad, bits (word13 k) = k ∧ bits (word13 (target k)) ∉ bad ∧
      (∀ y ∈ ball (word13 (target k)), y ∈ ball (word13 k)) := by
  decide +kernel

theorem extreme :
    ∀ b : Bool, (∀ y ∈ ball (constant b), y = flat b) ∧
    (∀ i ∈ range 14, shrink (parent (flat b) i) = constant b) := by
  decide +kernel

theorem all_singles {x : Word} (hl : x.length = 13) (hw : wt x = 1 ∨ wt x = 12) :
    bits x ∈ singles := by
  let f := fun z : Word => if (wt z = 1 ∨ wt z = 12) ∧ bits z ∉ singles then 1 else 0
  have h : cube 13 f = 0 := by decide +kernel
  rw [cube_eq] at h
  have hh := (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_words.mpr hl)).trans h.le
  simpa [f,hw] using hh

theorem shrink_info {x : Word} (hl : x.length = 13) :
    (shrink x).length = 13 ∧ bits (shrink x) ∉ bad ∧ ball (shrink x) ⊆ ball x := by
  unfold shrink
  split
  · rename_i hx
    have ht := table.2 (bits x) hx
    have he := label_unique (x:=word13 (bits x)) (y:=x) (by simp [word13,hl]) ht.1
    refine ⟨by simp [word13],ht.2.1,?_⟩
    intro y hy
    exact he ▸ ht.2.2 y hy
  · exact ⟨hl,by assumption,Subset.refl _⟩

theorem shrink_constant {x : Word} {b : Bool} (h : flat b ∈ ball x) :
    shrink x = constant b := by
  obtain ⟨d,hd,rfl⟩ := as_parent h
  apply (extreme b).2
  simp [flat] at hd
  exact mem_range.mpr (by omega)

#print axioms table
#print axioms extreme
#print axioms shrink_info
#print axioms all_singles
end VT.Normal13
