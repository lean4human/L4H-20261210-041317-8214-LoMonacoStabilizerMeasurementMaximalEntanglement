import Mathlib

open scoped BigOperators Matrix

abbrev LoMonacoStabilizer.Label (n : ℕ) := Fin n → Fin 2
abbrev LoMonacoStabilizer.State (n : ℕ) := LoMonacoStabilizer.Label n → ℂ
abbrev LoMonacoStabilizer.Operator (n : ℕ) :=
  Matrix (LoMonacoStabilizer.Label n) (LoMonacoStabilizer.Label n) ℂ

inductive LoMonacoStabilizer.Pauli where
  | I | X | Y | Z

def LoMonacoStabilizer.pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def LoMonacoStabilizer.pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

noncomputable def LoMonacoStabilizer.pauliMatrix :
    LoMonacoStabilizer.Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => 1
  | .X => LoMonacoStabilizer.pauliX
  | .Y => Complex.I • (LoMonacoStabilizer.pauliX * LoMonacoStabilizer.pauliZ)
  | .Z => LoMonacoStabilizer.pauliZ

noncomputable def LoMonacoStabilizer.wordOp {n : ℕ} (w : Fin n → LoMonacoStabilizer.Pauli) :
    LoMonacoStabilizer.Operator n :=
  Matrix.of fun x y => ∏ i, LoMonacoStabilizer.pauliMatrix (w i) (x i) (y i)

def LoMonacoStabilizer.Phase (c : ℂ) : Prop :=
  c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I

def LoMonacoStabilizer.IsPauli {n : ℕ} (u : (LoMonacoStabilizer.Operator n)ˣ) : Prop :=
  ∃ c : ℂ, LoMonacoStabilizer.Phase c ∧ ∃ w : Fin n → LoMonacoStabilizer.Pauli,
    (u : LoMonacoStabilizer.Operator n) = c • LoMonacoStabilizer.wordOp w

/-- Every Pauli factor outside the selected register is the identity. -/
def LoMonacoStabilizer.IsSupportedPauli {n : ℕ} (J : Set (Fin n))
    (u : (LoMonacoStabilizer.Operator n)ˣ) : Prop :=
  ∃ c : ℂ, LoMonacoStabilizer.Phase c ∧ ∃ w : Fin n → LoMonacoStabilizer.Pauli,
    (u : LoMonacoStabilizer.Operator n) = c • LoMonacoStabilizer.wordOp w ∧
      ∀ i ∉ J, w i = LoMonacoStabilizer.Pauli.I

structure LoMonacoStabilizer.IsStabilizerGroup {n : ℕ}
    (S : Subgroup (LoMonacoStabilizer.Operator n)ˣ) : Prop where
  pauli : ∀ u ∈ S, LoMonacoStabilizer.IsPauli u
  abelian : ∀ u ∈ S, ∀ v ∈ S, u * v = v * u
  excludes_neg_identity : (-1 : (LoMonacoStabilizer.Operator n)ˣ) ∉ S
  maximal : ∀ T : Subgroup (LoMonacoStabilizer.Operator n)ˣ,
    (∀ u ∈ T, LoMonacoStabilizer.IsPauli u) →
    (∀ u ∈ T, ∀ v ∈ T, u * v = v * u) →
    (-1 : (LoMonacoStabilizer.Operator n)ˣ) ∉ T → S ≤ T → T = S

structure LoMonacoStabilizer.StabilizerBasis (n m : ℕ) where
  group : Subgroup (LoMonacoStabilizer.Operator (n + m))ˣ
  stabilizer : LoMonacoStabilizer.IsStabilizerGroup group
  vectors : LoMonacoStabilizer.Label (n + m) → LoMonacoStabilizer.State (n + m)
  orthonormal : ∀ i j, (∑ x, star (vectors i x) * vectors j x) = if i = j then 1 else 0
  common_eigen : ∀ i, ∀ u ∈ group, ∃ eigen : ℂ,
    Matrix.mulVec (u : LoMonacoStabilizer.Operator (n + m)) (vectors i) = eigen • vectors i
  spans : Submodule.span ℂ (Set.range vectors) = ⊤

abbrev LoMonacoStabilizer.UnitState (m : ℕ) :=
  {ψ : EuclideanSpace ℂ (LoMonacoStabilizer.Label m) // ‖ψ‖ = 1}

noncomputable def LoMonacoStabilizer.ancillaEmbedding {n m : ℕ} (ψ : LoMonacoStabilizer.UnitState m) :
    Matrix (LoMonacoStabilizer.Label (n + m)) (LoMonacoStabilizer.Label n) ℂ :=
  (Matrix.kronecker (1 : LoMonacoStabilizer.Operator n) (Matrix.replicateCol Unit ψ.val)).submatrix
    (Fin.appendEquiv n m).symm (fun x => (x, ()))

/-- The POVM effect on the data obtained by contracting with the ancillary state. -/
noncomputable def LoMonacoStabilizer.effect {n m : ℕ} (ψ : LoMonacoStabilizer.UnitState m)
    (v : LoMonacoStabilizer.State (n + m)) : LoMonacoStabilizer.Operator n :=
  let A := LoMonacoStabilizer.ancillaEmbedding (n := n) ψ
  A.conjTranspose * Matrix.vecMulVec v (star v) * A

noncomputable def LoMonacoStabilizer.smu {n m : ℕ} (ψ : LoMonacoStabilizer.UnitState m)
    (B : LoMonacoStabilizer.StabilizerBasis n m) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range fun b => LoMonacoStabilizer.effect ψ (B.vectors b)))

noncomputable def LoMonacoStabilizer.supportedCard {n : ℕ}
    (S : Subgroup (LoMonacoStabilizer.Operator n)ˣ) (J : Set (Fin n)) : ℕ :=
  Nat.card {u : (LoMonacoStabilizer.Operator n)ˣ // u ∈ S ∧ LoMonacoStabilizer.IsSupportedPauli J u}

noncomputable def LoMonacoStabilizer.entanglementP {n m : ℕ}
    (S : Subgroup (LoMonacoStabilizer.Operator (n + m))ˣ) : ℚ :=
  let dataDim := Nat.log 2 (LoMonacoStabilizer.supportedCard S {i | i.val < n})
  let ancillaDim := Nat.log 2 (LoMonacoStabilizer.supportedCard S {i | n ≤ i.val})
  ((n : ℚ) + (m : ℚ) - (dataDim : ℚ) - (ancillaDim : ℚ)) / 2

def LoMonacoStabilizer.MaximallyEntangled {n m : ℕ} (B : LoMonacoStabilizer.StabilizerBasis n m) :
    Prop :=
  LoMonacoStabilizer.entanglementP (n := n) (m := m) B.group = ((min n m : ℕ) : ℚ)

/-- Lo Monaco et al., arXiv:2510.00157v2, Conjecture 1. -/
def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (ψ : LoMonacoStabilizer.UnitState m),
    ∃ B : LoMonacoStabilizer.StabilizerBasis n m,
      LoMonacoStabilizer.MaximallyEntangled B ∧
        ∀ B' : LoMonacoStabilizer.StabilizerBasis n m,
          LoMonacoStabilizer.smu ψ B' ≤ LoMonacoStabilizer.smu ψ B
