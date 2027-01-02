/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.Spectral.TraceForm
public import TauCeti.Analysis.InnerProductSpace.PairingSpace
public import TauCeti.Analysis.Jordan.OrderUnit
import TauCeti.Algebra.Jordan.Frame.Spectral

/-!
# The trace norm of a Euclidean Jordan algebra

Let `J` be a finite-dimensional formally real unital Jordan algebra over `ℝ`, and let
`B(x, y) = tr(x * y)` be its trace inner product (`TauCeti.Jordan.spectralTraceForm`). It is
positive definite, so `LinearMap.PairingSpace B` is a copy of `J` that is an inner product space
with inner product `B` and norm `√(B(x, x))`. The algebra `J` itself gets no global instance, which
would compete with the existing norms on algebras such as `ℝ`.

The trace norm is compared with the order-unit norm, the largest absolute value of an eigenvalue:
`‖x‖ₑ ≤ √(B(x, x)) ≤ √(tr 1) * ‖x‖ₑ`. In a nontrivial algebra, both bounds are attained. At a
primitive idempotent both norms are `1`, by
`TauCeti.IsPrimitiveIdempotent.spectralTraceForm_self_eq_one` and
`IsIdempotentElem.orderUnitNorm_eq_one`. At the unit `B(1, 1)` is `tr 1`, and the order-unit norm
is `1` by `TauCeti.Jordan.orderUnitNorm_one`.

## Main results

* `TauCeti.Jordan.isPosDef_spectralTraceForm`: the trace inner product makes a copy of `J` an inner
  product space.
* `TauCeti.Jordan.inner_equiv_spectralTraceForm`, `TauCeti.Jordan.norm_equiv_spectralTraceForm`: its
  inner product and its norm.
* `TauCeti.Jordan.orderUnitNorm_le_sqrt_spectralTraceForm_self`,
  `TauCeti.Jordan.sqrt_spectralTraceForm_self_le`: the comparison with the order-unit norm.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Propositions II.4.3 and III.4.4.
-/

public section

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

variable (J : Type*) [NonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J] [IsCommJordan J]
  [Module.Finite ℝ J] [IsFormallyReal J]

/-- The trace inner product is positive definite as a sesquilinear form over `ℝ`. This supplies the
inner product space `LinearMap.PairingSpace (spectralTraceForm ℝ J)`. -/
instance isPosDef_spectralTraceForm : LinearMap.IsPosDef (𝕜 := ℝ) (spectralTraceForm ℝ J) :=
  (isSymm_spectralTraceForm ℝ J).isPosDef (posDef_spectralTraceForm ℝ J)

variable {J}

/-- The inner product of the copy `LinearMap.PairingSpace (spectralTraceForm ℝ J)` of `J` is
`tr(x * y)`. -/
theorem inner_equiv_spectralTraceForm (x y : J) :
    inner ℝ (LinearMap.PairingSpace.equiv (𝕜 := ℝ) (spectralTraceForm ℝ J) x)
      (LinearMap.PairingSpace.equiv (𝕜 := ℝ) (spectralTraceForm ℝ J) y) =
        spectralTrace ℝ J (x * y) := by
  rw [LinearMap.PairingSpace.inner_def]
  -- `starRingEnd ℝ` is the identity, so the sesquilinear form is the bilinear one.
  exact spectralTraceForm_apply x y

/-- The norm of the copy `LinearMap.PairingSpace (spectralTraceForm ℝ J)` of `J` is the trace norm
`√(tr(x * x))`. -/
theorem norm_equiv_spectralTraceForm (x : J) :
    ‖LinearMap.PairingSpace.equiv (𝕜 := ℝ) (spectralTraceForm ℝ J) x‖ =
      √(spectralTraceForm ℝ J x x) := by
  rw [LinearMap.PairingSpace.norm_equiv, RCLike.re_to_real]

/-- The order-unit norm is at most the trace norm. -/
theorem orderUnitNorm_le_sqrt_spectralTraceForm_self (x : J) :
    orderUnitNorm J x ≤ √(spectralTraceForm ℝ J x x) := by
  obtain ⟨n, c, a, hc, rfl⟩ := exists_isJordanFrame_eq_sum_smul ℝ x
  rw [orderUnitNorm_eq_norm_of_isCompleteSystem hc.toIsCompleteSystem rfl,
    hc.spectralTraceForm_sum_smul_sum_smul, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  refine fun i ↦ Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (a j)) (Finset.mem_univ i)

/-- The square of the trace norm is at most `tr 1`, the size of any Jordan frame, times the square
of the order-unit norm. -/
theorem spectralTraceForm_self_le (x : J) :
    spectralTraceForm ℝ J x x ≤ spectralTrace ℝ J 1 * orderUnitNorm J x ^ 2 := by
  obtain ⟨n, c, a, hc, rfl⟩ := exists_isJordanFrame_eq_sum_smul ℝ x
  rw [orderUnitNorm_eq_norm_of_isCompleteSystem hc.toIsCompleteSystem rfl,
    hc.spectralTraceForm_sum_smul_sum_smul, hc.spectralTrace_one ℝ, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ ?_
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm a i) 2

/-- The trace norm is at most `√(tr 1)` times the order-unit norm. -/
theorem sqrt_spectralTraceForm_self_le (x : J) :
    √(spectralTraceForm ℝ J x x) ≤ √(spectralTrace ℝ J 1) * orderUnitNorm J x := by
  rw [← Real.sqrt_sq (apply_nonneg (orderUnitNorm J) x), ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (spectralTraceForm_self_le x)

end TauCeti.Jordan
