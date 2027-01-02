/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.Simple.Basic
public import TauCeti.Algebra.Jordan.Spectral.Trace
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The trace inner product of a formally real Jordan algebra

Let `J` be a finite-dimensional formally real unital Jordan algebra over a real closed field. The
spectral trace gives the symmetric bilinear form `B(x, y) = tr(x * y)`. It is associative and
positive definite, every derivation is skew for it, and every Jordan frame is orthonormal for it.
So `B(x, x)` is the sum of the squares of the eigenvalues of `x`, counted with multiplicity.

On a simple algebra every associative bilinear form is a multiple of `B`. For the form
`Tr(L_{x * y})` the factor is `dim J / tr 1`, where `tr 1` is the size of any Jordan frame. In
particular left multiplication by a primitive idempotent has trace `dim J / tr 1`.

## Main definitions

* `TauCeti.Jordan.spectralTraceForm K J`: the bilinear form `(x, y) ↦ tr(x * y)`.

## Main results

* `TauCeti.Jordan.spectralTraceForm_assoc`, `TauCeti.Jordan.posDef_spectralTraceForm`: the form is
  associative and positive definite.
* `TauCeti.Jordan.spectralTraceForm_derivation`: derivations are skew for it.
* `TauCeti.Jordan.IsJordanFrame.spectralTraceForm_apply_eq_ite`: Jordan frames are orthonormal.
* `TauCeti.Jordan.IsSimpleJordan.eq_smul_spectralTraceForm`,
  `TauCeti.Jordan.IsSimpleJordan.mulTrace_eq_smul_spectralTrace`: associative forms on a simple
  algebra, and the factor for the trace of left multiplication.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Propositions II.4.3 and III.4.4.
-/

public section

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

section Form

variable (K J : Type*) [Field K] [IsRealClosed K] [NonAssocCommRing J] [Module K J]
  [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

/-- The bilinear form `(x, y) ↦ tr(x * y)` of a finite-dimensional formally real Jordan algebra. -/
noncomputable def spectralTraceForm : LinearMap.BilinForm K J :=
  (LinearMap.mul K J).compr₂ (spectralTrace K J)

variable {K J} {ι : Type*}

@[simp]
theorem spectralTraceForm_apply (x y : J) :
    spectralTraceForm K J x y = spectralTrace K J (x * y) := (rfl)

/-- The trace inner product is symmetric. -/
theorem spectralTraceForm_comm (x y : J) :
    spectralTraceForm K J x y = spectralTraceForm K J y x := by
  simp only [spectralTraceForm_apply, mul_comm]

variable (K J) in
/-- The trace inner product is symmetric, as a bilinear form. -/
theorem isSymm_spectralTraceForm : (spectralTraceForm K J).IsSymm :=
  ⟨spectralTraceForm_comm⟩

/-- The trace inner product is associative: left multiplications are self-adjoint for it. -/
theorem spectralTraceForm_assoc (x y z : J) :
    spectralTraceForm K J (x * y) z = spectralTraceForm K J y (x * z) := by
  rw [spectralTraceForm_apply, mul_comm x y, spectralTrace_assoc, spectralTraceForm_apply]

/-- Every derivation is skew-adjoint for the trace inner product. -/
theorem spectralTraceForm_derivation (D : derivationLieAlgebra K J) (x y : J) :
    spectralTraceForm K J ((D : Module.End K J) x) y +
      spectralTraceForm K J x ((D : Module.End K J) y) = 0 := by
  rw [spectralTraceForm_apply, spectralTraceForm_apply, ← map_add, ← derivationLieAlgebra.leibniz,
    spectralTrace_derivation]

/-- Jordan isomorphisms are isometries for the trace inner products. -/
theorem spectralTraceForm_map {J' : Type*} [NonAssocCommRing J'] [Module K J']
    [SMulCommClass K J' J'] [IsCommJordan J'] [Module.Finite K J'] [IsFormallyReal J'] {F : Type*}
    [EquivLike F J J'] [RingEquivClass F J J'] [MulActionHomClass F K J J'] (φ : F) (x y : J) :
    spectralTraceForm K J' (φ x) (φ y) = spectralTraceForm K J x y := by
  rw [spectralTraceForm_apply, ← map_mul, spectralTrace_map, spectralTraceForm_apply]

/-- The trace inner product of two combinations of a Jordan frame is the dot product of the
coefficients. -/
theorem IsJordanFrame.spectralTraceForm_sum_smul_sum_smul [Fintype ι] {c : ι → J}
    (hc : IsJordanFrame c) (a b : ι → K) :
    spectralTraceForm K J (∑ i, a i • c i) (∑ i, b i • c i) = ∑ i, a i * b i := by
  rw [spectralTraceForm_apply, hc.spectralTrace_sum_smul_mul_sum_smul]

variable (K) in
/-- A primitive idempotent has length one for the trace inner product. -/
theorem _root_.TauCeti.IsPrimitiveIdempotent.spectralTraceForm_self_eq_one {p : J}
    (hp : IsPrimitiveIdempotent p) : spectralTraceForm K J p p = 1 := by
  rw [spectralTraceForm_apply, hp.isIdempotentElem.eq, hp.spectralTrace_eq_one K]

variable (K) in
/-- A Jordan frame is orthonormal for the trace inner product. -/
theorem IsJordanFrame.spectralTraceForm_apply_eq_ite [Fintype ι] [DecidableEq ι] {c : ι → J}
    (hc : IsJordanFrame c) (i j : ι) :
    spectralTraceForm K J (c i) (c j) = if i = j then 1 else 0 := by
  split_ifs with h
  · rw [h, (hc.isPrimitive j).spectralTraceForm_self_eq_one K]
  · rw [spectralTraceForm_apply, hc.orthogonal h, map_zero]

variable (K J)

/-- The trace inner product is positive definite. -/
theorem posDef_spectralTraceForm [LinearOrder K] [IsStrictOrderedRing K] :
    (LinearMap.BilinMap.toQuadraticMap (spectralTraceForm K J)).PosDef := fun x hx ↦ by
  rw [LinearMap.BilinMap.toQuadraticMap_apply, spectralTraceForm_apply]
  exact spectralTrace_mul_self_pos hx

/-- The trace inner product is nondegenerate. -/
theorem nondegenerate_spectralTraceForm : (spectralTraceForm K J).Nondegenerate := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  exact LinearMap.BilinForm.nondegenerate_of_anisotropic _
    (posDef_spectralTraceForm K J).anisotropic

/-- In a nontrivial algebra the spectral trace of the unit, the size of any Jordan frame, is
positive. -/
theorem spectralTrace_one_pos [LinearOrder K] [IsStrictOrderedRing K] [Nontrivial J] :
    0 < spectralTrace K J 1 := by
  simpa using spectralTrace_mul_self_pos (K := K) (one_ne_zero (α := J))

/-! ### Simple algebras -/

variable {K J}

/-- On a simple algebra every associative bilinear form `b` is `b 1 1 / tr 1` times the trace inner
product. -/
theorem IsSimpleJordan.eq_smul_spectralTraceForm (hs : IsSimpleJordan K J)
    {b : LinearMap.BilinForm K J} (hb : ∀ x y z, b (x * y) z = b y (x * z)) :
    b = (b 1 1 / spectralTrace K J 1) • spectralTraceForm K J := by
  have := hs.nontrivial
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  obtain ⟨c, rfl⟩ := hs.exists_eq_smul (nondegenerate_spectralTraceForm K J)
    spectralTraceForm_assoc hb
  simp [(spectralTrace_one_pos K J).ne']

/-- On a simple algebra the trace of left multiplication by `x` is `dim J / tr 1` times the spectral
trace of `x`. -/
theorem IsSimpleJordan.mulTrace_eq_smul_spectralTrace (hs : IsSimpleJordan K J) :
    mulTrace K = (Module.finrank K J / spectralTrace K J 1 : K) • spectralTrace K J := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  ext x
  have h := LinearMap.congr_fun₂ (hs.eq_smul_spectralTraceForm (traceForm_assoc K)) 1 x
  simpa [LinearMap.mulLeft_one] using h

/-- On a simple algebra left multiplication by a primitive idempotent has trace `dim J / tr 1`. -/
theorem IsSimpleJordan.mulTrace_eq_div_of_isPrimitiveIdempotent (hs : IsSimpleJordan K J) {p : J}
    (hp : IsPrimitiveIdempotent p) :
    mulTrace K p = Module.finrank K J / spectralTrace K J 1 := by
  rw [hs.mulTrace_eq_smul_spectralTrace, LinearMap.smul_apply, hp.spectralTrace_eq_one K,
    smul_eq_mul, mul_one]

end Form

end TauCeti.Jordan
