-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Measurement.StabilizerPovmMaximalEntanglementRefutation

open scoped BigOperators
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence
open D5.S3.Quantum.Measurement.StabilizerPovmMaximalEntanglementRefutation

private def pauliEquiv : LoMonacoStabilizer.Pauli ≃ Pauli where
  toFun := fun
    | .I => .I
    | .X => .X
    | .Y => .Y
    | .Z => .Z
  invFun := fun
    | .I => .I
    | .X => .X
    | .Y => .Y
    | .Z => .Z
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

private theorem pauliMatrix_eq (p : LoMonacoStabilizer.Pauli) :
    LoMonacoStabilizer.pauliMatrix p = pauliMatrix (pauliEquiv p) := by
  cases p <;> rfl

private theorem wordToUpstream {n : ℕ} (w : Fin n → LoMonacoStabilizer.Pauli) :
    LoMonacoStabilizer.wordOp w = wordOp (fun i => pauliEquiv (w i)) := by
  apply Matrix.ext
  intro x y
  change (∏ i, LoMonacoStabilizer.pauliMatrix (w i) (x i) (y i)) =
    ∏ i, pauliMatrix (pauliEquiv (w i)) (x i) (y i)
  apply Finset.prod_congr rfl
  intro i _
  rw [pauliMatrix_eq]

private theorem wordFromUpstream {n : ℕ} (w : Fin n → Pauli) :
    wordOp w = LoMonacoStabilizer.wordOp (fun i => pauliEquiv.symm (w i)) := by
  simpa only [Equiv.apply_symm_apply] using
    (wordToUpstream (fun i => pauliEquiv.symm (w i))).symm

private theorem pauli_iff {n : ℕ} (u : (Operator n)ˣ) :
    LoMonacoStabilizer.IsPauli u ↔ u ∈ pauliGroup n := by
  constructor
  · rintro ⟨c, hc, w, hw⟩
    exact ⟨c, hc, fun i => pauliEquiv (w i),
      hw.trans (congrArg (fun A : Operator n => c • A) (wordToUpstream w))⟩
  · rintro ⟨c, hc, w, hw⟩
    exact ⟨c, hc, fun i => pauliEquiv.symm (w i),
      hw.trans (congrArg (fun A : Operator n => c • A) (wordFromUpstream w))⟩

private theorem supported_iff {n : ℕ} (J : Set (Fin n)) (u : (Operator n)ˣ) :
    LoMonacoStabilizer.IsSupportedPauli J u ↔ u ∈ supportedPauliGroup n J := by
  constructor
  · rintro ⟨c, hc, w, hw, hs⟩
    refine ⟨c, hc, fun i => pauliEquiv (w i),
      hw.trans (congrArg (fun A : Operator n => c • A) (wordToUpstream w)), ?_⟩
    intro i hi
    change pauliEquiv (w i) = Pauli.I
    rw [hs i hi] <;> rfl
  · rintro ⟨c, hc, w, hw, hs⟩
    refine ⟨c, hc, fun i => pauliEquiv.symm (w i),
      hw.trans (congrArg (fun A : Operator n => c • A) (wordFromUpstream w)), ?_⟩
    intro i hi
    change pauliEquiv.symm (w i) = LoMonacoStabilizer.Pauli.I
    rw [hs i hi] <;> rfl

private def toUpstreamGroup {n : ℕ} (S : Subgroup (Operator n)ˣ)
    (h : LoMonacoStabilizer.IsStabilizerGroup S) : StabilizerGroup n where
  subgroup := S
  pauli := by
    intro u hu
    exact (pauli_iff u).mp (h.pauli u hu)
  abelian := h.abelian
  excludes_neg_identity := h.excludes_neg_identity
  maximal := by
    intro T hT hab hneg hle
    apply h.maximal T _ hab hneg hle
    intro u hu
    exact (pauli_iff u).mpr (hT hu)

private theorem fromUpstreamGroup {n : ℕ} (S : StabilizerGroup n) :
    LoMonacoStabilizer.IsStabilizerGroup S.subgroup := by
  refine ⟨fun u hu => (pauli_iff u).mpr (S.pauli hu), S.abelian, S.excludes_neg_identity, ?_⟩
  intro T hT hab hneg hle
  apply S.maximal T _ hab hneg hle
  intro u hu
  exact (pauli_iff u).mp (hT u hu)

private def toUpstreamBasis {n m : ℕ} (B : LoMonacoStabilizer.StabilizerBasis n m) :
    StabilizerBasis n m where
  group := toUpstreamGroup B.group B.stabilizer
  vectors := B.vectors
  orthonormal := B.orthonormal
  common_eigen := B.common_eigen
  spans := B.spans

private def fromUpstreamBasis {n m : ℕ} (B : StabilizerBasis n m) :
    LoMonacoStabilizer.StabilizerBasis n m where
  group := B.group.subgroup
  stabilizer := fromUpstreamGroup B.group
  vectors := B.vectors
  orthonormal := B.orthonormal
  common_eigen := B.common_eigen
  spans := B.spans

private theorem supportedCard_eq {n : ℕ} (S : Subgroup (Operator n)ˣ) (J : Set (Fin n)) :
    Nat.card (S ⊓ supportedPauliGroup n J : Subgroup (Operator n)ˣ) =
      LoMonacoStabilizer.supportedCard S J := by
  unfold LoMonacoStabilizer.supportedCard
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro u
  change (u ∈ S ∧ u ∈ supportedPauliGroup n J) ↔
    (u ∈ S ∧ LoMonacoStabilizer.IsSupportedPauli J u)
  exact and_congr Iff.rfl (supported_iff J u).symm

private theorem entanglement_eq {n m : ℕ} (B : LoMonacoStabilizer.StabilizerBasis n m) :
    entanglementP (toUpstreamBasis B).group =
      LoMonacoStabilizer.entanglementP (n := n) (m := m) B.group := by
  simp only [entanglementP, dimData, dimAncilla, dataSubgroup, ancillaSubgroup, supportedCard_eq,
    LoMonacoStabilizer.entanglementP, toUpstreamBasis, toUpstreamGroup]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Quantum.Measurement.StabilizerPovmMaximalEntanglementRefutation.result
  intro n m ψ
  obtain ⟨B, hmax, hopt⟩ := h n m ψ
  refine ⟨toUpstreamBasis B, ?_, ?_⟩
  · change entanglementP (toUpstreamBasis B).group = ((min n m : ℕ) : ℚ)
    exact (entanglement_eq B).trans hmax
  · intro B'
    change LoMonacoStabilizer.smu ψ (fromUpstreamBasis B') ≤ LoMonacoStabilizer.smu ψ B
    exact hopt (fromUpstreamBasis B')
