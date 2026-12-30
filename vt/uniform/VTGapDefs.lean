import VTBoxSpec

/-! Shared definitions for the gap picture (paper, section "The gap picture").

A k-subset B of Z/m, read from a base point b ∈ B, has a gap vector g : Fin k → ℕ
(g i = number of non-elements between the i-th and the (i+1)-th element), with total
N = m - k. Moving the base point to the next element rotates g (`rot`). Moving the i-th
element one step forward is `mv g i` = g - e_i + e_{i-1}. Necklaces (translation orbits of
k-subsets) correspond to rotation orbits of gap vectors.

The polynomial model: monomials x^g in MvPolynomial (Fin k) ℂ. `Tr` sends x_i to x_{i-1},
so Tr x^g = x^{rot g}. An operator is move supported if it sends x^g into the span of the
x^{mv g i} with g i ≥ 1. -/
noncomputable section
namespace VT.Gap
open Finset MvPolynomial

section Defs
variable {k : ℕ} [NeZero k]

/-- Rotation of a gap vector: (rot g) i = g (i + 1). -/
def rot (g : Fin k → ℕ) : Fin k → ℕ := fun i => g (i + 1)

/-- Move of the i-th element: g - e_i + e_{i-1} (meant for 1 ≤ g i). -/
def mv (g : Fin k → ℕ) (i : Fin k) : Fin k → ℕ :=
  fun j => g j - (if j = i then 1 else 0) + (if j = i - 1 then 1 else 0)

/-- Same rotation orbit. -/
def SameOrbit (g g' : Fin k → ℕ) : Prop := ∃ s : ℕ, rot^[s] g = g'

/-- Trivial stabilizer under rotation. -/
def Aper (g : Fin k → ℕ) : Prop := ∀ s : ℕ, rot^[s] g = g → k ∣ s

/-- Total number of chips. -/
def total (g : Fin k → ℕ) : ℕ := ∑ i, g i

/-- The box statement for k boxes and N chips: a map σ on aperiodic gap vectors of total N,
well defined and injective on rotation orbits, keeping total and aperiodicity, such that some
move of g lands in the orbit of σ g. -/
def BoxCover (k N : ℕ) [NeZero k] : Prop :=
  ∃ σ : (Fin k → ℕ) → (Fin k → ℕ),
    (∀ g, total g = N → Aper g →
        total (σ g) = N ∧ Aper (σ g) ∧ ∃ i, 1 ≤ g i ∧ SameOrbit (mv g i) (σ g)) ∧
    (∀ g g', total g = N → Aper g → SameOrbit g g' → SameOrbit (σ g) (σ g')) ∧
    (∀ g g', total g = N → total g' = N → Aper g → Aper g' →
        SameOrbit (σ g) (σ g') → SameOrbit g g')

/-- Index sum of a count vector. -/
def idx (a : Fin k → ℕ) : ℕ := ∑ j, a j * j.val

/-- Vanishing count vector: Σ_j a_j ζ^j = 0. -/
def Vanish (ζ : ℂ) (a : Fin k → ℕ) : Prop := ∑ j, (a j : ℂ) * ζ ^ j.val = 0

/-- Main (cycle) coefficient for two bodies: Σ_y ζ^y a_y a_{y+ω}. -/
def cyc2 (ζ : ℂ) (a : Fin k → ℕ) (ω : Fin k) : ℂ :=
  ∑ y : Fin k, ζ ^ y.val * (a y : ℂ) * (a (y + ω) : ℂ)

/-- Main coefficient for three bodies (the two 3-cycles). -/
def cyc3 (ζ : ℂ) (a : Fin k → ℕ) (ω₂ ω₃ : Fin k) : ℂ :=
  ∑ y : Fin k, ζ ^ y.val * (a y : ℂ) * (a (y + ω₂ + ω₃) : ℂ) *
    ((a (y + ω₃) : ℂ) + (a (y + ω₂) : ℂ))

/-- Main coefficient for four bodies (the six 4-cycles). -/
def cyc4 (ζ : ℂ) (a : Fin k → ℕ) (ω₂ ω₃ ω₄ : Fin k) : ℂ :=
  ∑ y : Fin k, ζ ^ y.val * (a y : ℂ) * (a (y + ω₂ + ω₃ + ω₄) : ℂ) *
    ((a (y + ω₃ + ω₄) : ℂ) * ((a (y + ω₃) : ℂ) + (a (y + ω₄) : ℂ)) +
     (a (y + ω₂ + ω₄) : ℂ) * ((a (y + ω₂) : ℂ) + (a (y + ω₄) : ℂ)) +
     (a (y + ω₂ + ω₃) : ℂ) * ((a (y + ω₂) : ℂ) + (a (y + ω₃) : ℂ)))

/-- Generic points for three and four bodies: no proper partial sum of
(|ω|, -ω₂, ..., -ω_h) vanishes. -/
def Generic3 (ω₂ ω₃ : Fin k) : Prop := ω₂ ≠ 0 ∧ ω₃ ≠ 0 ∧ ω₂ + ω₃ ≠ 0

def Generic4 (ω₂ ω₃ ω₄ : Fin k) : Prop :=
  ω₂ ≠ 0 ∧ ω₃ ≠ 0 ∧ ω₄ ≠ 0 ∧ ω₂ + ω₃ ≠ 0 ∧ ω₂ + ω₄ ≠ 0 ∧ ω₃ + ω₄ ≠ 0 ∧
    ω₂ + ω₃ + ω₄ ≠ 0

/-- A nonzero main coefficient at a generic point, for two, three or four bodies. -/
def LevelWitness (ζ : ℂ) (a : Fin k → ℕ) : Prop :=
  (∃ ω : Fin k, ω ≠ 0 ∧ cyc2 ζ a ω ≠ 0) ∨
  (∃ ω₂ ω₃ : Fin k, Generic3 ω₂ ω₃ ∧ cyc3 ζ a ω₂ ω₃ ≠ 0) ∨
  (∃ ω₂ ω₃ ω₄ : Fin k, Generic4 ω₂ ω₃ ω₄ ∧ cyc4 ζ a ω₂ ω₃ ω₄ ≠ 0)

/-- The polynomial ring in the box variables. -/
abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℂ

/-- Tr x_i = x_{i-1}, so Tr x^g = x^{rot g}. -/
def Tr : Poly k →ₐ[ℂ] Poly k := MvPolynomial.rename (fun i : Fin k => i - 1)

/-- Γ sends every monomial x^g into the span of the x^{mv g i} with 1 ≤ g i. -/
def MoveSupported (Γ : Poly k →ₗ[ℂ] Poly k) : Prop :=
  ∀ g : Fin k →₀ ℕ, ∀ h ∈ (Γ (monomial g 1)).support, ∃ i, 1 ≤ g i ∧ ⇑h = mv (⇑g) i

/-- Membership in V_χ for degree N: homogeneous of degree N with Tr f = χ f. -/
def InV (N : ℕ) (χ : ℂ) (f : Poly k) : Prop := f.IsHomogeneous N ∧ Tr f = χ • f

end Defs

/-- The box statement with the positivity of k packaged in. -/
def BoxStmt (k N : ℕ) : Prop := ∃ h : 0 < k, @BoxCover k N (NeZero.of_pos h)

end VT.Gap

#check @VT.Gap.BoxCover
#check @VT.Gap.MoveSupported
#check @VT.Gap.InV
