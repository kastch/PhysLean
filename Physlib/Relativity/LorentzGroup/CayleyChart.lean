/-
Copyright (c) 2026 Nikolai Kashcheev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolai Kashcheev
-/
module

public import Physlib.Relativity.LorentzGroup.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Cayley coordinates on the Lorentz group

Local coordinates at the identity with the usual normalization of boosts and rotations.

## i. Overview

Cayley coordinates let us vary a frame through boost and rotation generators while preserving
the Minkowski product exactly. For a generator `X`, the Lorentz matrix with coordinates
`t • X` has derivative `X` at `t = 0`.

## ii. Key results

* `LorentzGroup.cayleyOpenPartialHomeomorph` gives a local parametrization and its inverse.
* `LorentzGroup.analyticAt_cayleyCoordinates` gives an analytic extension to ambient matrices.
* `LorentzGroup.hasFDerivAt_cayleyOpenPartialHomeomorph_zero` gives the differential at zero.

## iii. Table of contents

- A. Infinitesimal Lorentz transformations
- B. Cayley coordinates
  - B.1. The Cayley chart
  - B.2. Domains and matrix formulas
  - B.3. Extension to ambient matrices
- C. The differential at the identity

## iv. References

* None.
-/

public section

open Matrix minkowskiMatrix ContinuousLinearMap
open scoped Matrix.Norms.Operator

noncomputable section

namespace LorentzGroup

local notation "Mat[" d "]" => Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ

/-!
## A. Infinitesimal Lorentz transformations

For a curve of Lorentz transformations with `Λ(0) = 1`, write `X = Λ'(0)`.
Differentiating `Λᵀ η Λ = η` gives `Xᵀ η + η X = 0`, or `dual X = -X`.
-/

/-- The infinitesimal generators of Lorentz transformations in `d` spatial dimensions. -/
abbrev modelSubmodule (d : ℕ) : Submodule ℝ (Mat[d]) :=
  skewAdjointMatricesSubmodule (minkowskiMatrix (d := d))

variable {d : ℕ}

/-- A matrix is a Lorentz generator exactly when it is skew-adjoint for the Minkowski product. -/
lemma mem_modelSubmodule_iff (X : Mat[d]) : X ∈ modelSubmodule d ↔ dual X = -X := by
  rw [modelSubmodule, mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, IsAdjointPair,
    mul_neg]
  constructor
  · intro h
    rw [dual, mul_assoc, h, mul_neg, ← mul_assoc, minkowskiMatrix.sq, one_mul]
  · intro h
    have h' := congrArg (fun A : Mat[d] => minkowskiMatrix * A) h
    simpa only [dual, mul_neg, ← mul_assoc, minkowskiMatrix.sq, one_mul] using h'

/-!
## B. Cayley coordinates

### B.1. The Cayley chart

For a generator `X`, put `Y = (1/2) • X`. The factors `1 + Y` and `1 - Y` commute and are
Minkowski duals, so `Λ = (1 + Y) * (1 - Y)⁻¹` preserves the metric when `1 - Y` is invertible.
The inverse `X = 2 • ((Λ - 1) * (Λ + 1)⁻¹)` excludes transformations with eigenvalue `-1`.

For the boost generator `K` along axis `i`, take `K₀ᵢ = Kᵢ₀ = 1` and all other entries zero.
With `X = -s • K` the chart gives `Λ₀₀ = (1 + s²/4) / (1 - s²/4)` for `s ≠ ±2`.
For `|s| > 2` the transformation reverses time orientation.
-/

/-- The Cayley transform before rescaling the generator. -/
private def forward (X : Mat[d]) : Mat[d] := (1 + X) * (1 - X)⁻¹

/-- The inverse of the unscaled Cayley transform. -/
private def backward (L : Mat[d]) : Mat[d] := (L - 1) * (L + 1)⁻¹

/-- A linear projection onto the space of Lorentz generators. -/
private def modelProjection (d : ℕ) : Mat[d] →L[ℝ] modelSubmodule d :=
  let h := Submodule.exists_isCompl (modelSubmodule d)
  ((modelSubmodule d).projectionOnto h.choose h.choose_spec).toContinuousLinearMap

/-- The projected inverse used for the Cayley chart. -/
private def localCayleyCoordinates (d : ℕ) (A : Mat[d]) : modelSubmodule d :=
  (2 : ℝ) • modelProjection d (backward A)

private lemma unit_two : IsUnit (1 + 1 : Mat[d]) := by
  have h : IsUnit (1 + 1 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_add, map_one] using h.map (algebraMap ℝ (Mat[d]))

private lemma forward_mul (X : Mat[d]) (h : IsUnit (1 - X)) :
    forward X * (1 - X) = 1 + X := by
  rw [forward, mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h), mul_one]

/-- The normalized Cayley transform on its domain, with the identity as the value outside. -/
private def toGroup (X : modelSubmodule d) : LorentzGroup d := by
  classical
  exact if h : IsUnit (1 - (1 / 2 : ℝ) • X.val) then
    ⟨_, forward_mem ((1 / 2 : ℝ) • X) h⟩ else 1
where
  -- Clearing the denominator gives `C (1 - Y) = 1 + Y`. Taking its dual gives
  -- `(1 + Y) dual C = 1 - Y`, so cancellation proves `dual C * C = 1`.
  forward_mem (X : modelSubmodule d) (h : IsUnit (1 - X.val)) :
      forward X.val ∈ LorentzGroup d := by
    have hx := (mem_modelSubmodule_iff _).mp X.property
    have hp : IsUnit (1 + X.val) := by
      rw [← sub_neg_eq_add, ← hx, ← dual_id, ← dual_sub, isUnit_iff_isUnit_det, det_dual]
      exact (isUnit_iff_isUnit_det _).mp h
    have hd : (1 + X.val) * dual (forward X.val) = 1 - X.val := by
      have hd := congrArg dual (forward_mul X.val h)
      rw [dual_mul, dual_sub, dual_add, dual_id, hx, sub_neg_eq_add] at hd
      simpa only [sub_eq_add_neg] using hd
    have hc : (1 - X.val) * forward X.val = 1 + X.val := by
      rw [forward, ← mul_assoc, show (1 - X.val) * (1 + X.val) = (1 + X.val) * (1 - X.val) by
        noncomm_ring, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp h)]
    rw [LorentzGroup.mem_iff_dual_mul_self, ← hp.mul_right_inj, ← mul_assoc, hd, hc, mul_one]

private lemma toGroup_val (X : modelSubmodule d) (h : IsUnit (1 - (1 / 2 : ℝ) • X.val)) :
    (toGroup X).val = forward ((1 / 2 : ℝ) • X.val) := by
  rw [toGroup, dite_eq_left h]
  rfl

/-- The Cayley chart from generators `X` with invertible `1 - (1/2) • X` to Lorentz
transformations with no eigenvalue `-1`. -/
def cayleyOpenPartialHomeomorph (d : ℕ) :
    OpenPartialHomeomorph (modelSubmodule d) (LorentzGroup d) where
  toFun := toGroup
  invFun L := localCayleyCoordinates d L.val
  source := {X | IsUnit (1 - (1 / 2 : ℝ) • X.val)}
  target := {L | IsUnit (L.val + 1)}
  map_source' X h := toGroup_target X h
  map_target' L h := coordinates_source L h
  left_inv' X h := by
    apply Subtype.ext
    rw [coordinates_val _ (toGroup_target X h), toGroup_val X h, backward_forward _ h,
      smul_smul, mul_one_div, div_self (by norm_num), one_smul]
  right_inv' L h := by
    apply Subtype.ext
    rw [toGroup_val _ (coordinates_source L h), half_coordinates L h, forward_backward _ h]
  open_source := by
    have hc : Continuous (fun X : modelSubmodule d => 1 - (1 / 2 : ℝ) • X.val) :=
      continuous_const.sub (continuous_subtypeVal.const_smul (1 / 2 : ℝ))
    exact Units.isOpen.preimage hc
  open_target := Units.isOpen.preimage (continuous_subtypeVal.add continuous_const)
  continuousOn_toFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    refine ContinuousOn.congr ?_ (fun X h => toGroup_val X h)
    exact fun X h => (analytic_forward X h).continuousAt.continuousWithinAt
  continuousOn_invFun := by
    intro L h
    exact ((analyticAt_coordinates L.val h).continuousAt.comp
      continuous_subtypeVal.continuousAt).continuousWithinAt
where
  analytic_forward (X : modelSubmodule d) (h : IsUnit (1 - (1 / 2 : ℝ) • X.val)) :
      AnalyticAt ℝ (fun Y : modelSubmodule d => forward ((1 / 2 : ℝ) • Y.val)) X := by
    have hi : AnalyticAt ℝ (fun Y : Mat[d] => (1 - Y)⁻¹) ((1 / 2 : ℝ) • X.val) := by
      simp only [nonsing_inv_eq_ringInverse]
      exact (analyticOnNhd_inverse _ h).comp (analyticAt_const.sub analyticAt_id)
    exact ((analyticAt_const.add analyticAt_id).mul hi).comp
      (f := fun Y : modelSubmodule d => (1 / 2 : ℝ) • Y.val) (x := X)
      (((1 / 2 : ℝ) • (modelSubmodule d).subtypeL).analyticAt X)

  analyticAt_coordinates (A : Mat[d]) (h : IsUnit (A + 1)) :
      AnalyticAt ℝ (localCayleyCoordinates d) A := by
    have hi : AnalyticAt ℝ (fun Y : Mat[d] => (Y + 1)⁻¹) A := by
      simp only [nonsing_inv_eq_ringInverse]
      have ha : AnalyticAt ℝ (fun Y : Mat[d] => Y + 1) A := analyticAt_id.add analyticAt_const
      exact (analyticOnNhd_inverse (A + 1) h).comp (f := fun Y : Mat[d] => Y + 1) (x := A) ha
    have hb : AnalyticAt ℝ backward A := (analyticAt_id.sub analyticAt_const).mul hi
    exact (analyticAt_const (v := (2 : ℝ))).smul (((modelProjection d).analyticAt _).comp hb)

  toGroup_target (X : modelSubmodule d) (h : IsUnit (1 - (1 / 2 : ℝ) • X.val)) :
      IsUnit ((toGroup X).val + 1) := by
    rw [toGroup_val X h]
    exact forward_unit _ h

  coordinates_source (L : LorentzGroup d) (h : IsUnit (L.val + 1)) :
      IsUnit (1 - (1 / 2 : ℝ) • (localCayleyCoordinates d L.val).val) := by
    rw [half_coordinates L h]
    exact backward_unit L.val h

  coordinates_val (L : LorentzGroup d) (h : IsUnit (L.val + 1)) :
      (localCayleyCoordinates d L.val).val = (2 : ℝ) • backward L.val := by
    have hp : modelProjection d (backward L.val) = ⟨_, backward_mem L h⟩ :=
      Submodule.projectionOnto_apply_of_mem_left _ _
    rw [localCayleyCoordinates, hp]
    rfl

  half_coordinates (L : LorentzGroup d) (h : IsUnit (L.val + 1)) :
      (1 / 2 : ℝ) • (localCayleyCoordinates d L.val).val = backward L.val := by
    rw [coordinates_val L h, smul_smul, one_div, inv_mul_cancel₀ (by norm_num), one_smul]

  forward_unit (X : Mat[d]) (h : IsUnit (1 - X)) : IsUnit (forward X + 1) := by
    have e : (forward X + 1) * (1 - X) = 1 + 1 := by
      rw [add_mul, forward_mul X h, one_mul]
      abel
    exact isUnit_of_mul_isUnit_left (e.symm ▸ unit_two)

  backward_mul (L : Mat[d]) (h : IsUnit (L + 1)) :
      backward L * (L + 1) = L - 1 := by
    rw [backward, mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h), mul_one]

  -- The dual of the coordinate equation, multiplied on the left by `Λ`,
  -- gives `(Λ + 1) dual Y = 1 - Λ`.
  backward_mem (L : LorentzGroup d) (h : IsUnit (L.val + 1)) :
      backward L.val ∈ modelSubmodule d := by
    have hd := congrArg dual (backward_mul L.val h)
    rw [dual_mul, dual_add, dual_sub, dual_id] at hd
    have hd' := congrArg (fun A : Mat[d] => L.val * A) hd
    have hu : L.val * dual L.val = 1 := L.property
    simp only [← mul_assoc L.val (dual L.val + 1), mul_add, mul_sub, hu, mul_one] at hd'
    have hc : (L.val + 1) * backward L.val = L.val - 1 := by
      rw [backward, ← mul_assoc, show (L.val + 1) * (L.val - 1) =
        (L.val - 1) * (L.val + 1) by noncomm_ring,
        mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp h)]
    rw [mem_modelSubmodule_iff, ← h.mul_right_inj, mul_neg, hc]
    simpa only [add_comm (1 : Mat[d]) L.val, neg_sub] using hd'

  backward_unit (L : Mat[d]) (h : IsUnit (L + 1)) : IsUnit (1 - backward L) := by
    have e : (1 - backward L) * (L + 1) = 1 + 1 := by
      rw [sub_mul, backward_mul L h, one_mul]
      abel
    exact isUnit_of_mul_isUnit_left (e.symm ▸ unit_two)

  backward_forward (X : Mat[d]) (h : IsUnit (1 - X)) : backward (forward X) = X := by
    have h' := forward_unit X h
    rw [← h'.mul_left_inj, backward_mul _ h', ← h.mul_left_inj, sub_mul, mul_assoc,
      add_mul, forward_mul X h, one_mul]
    noncomm_ring

  forward_backward (L : Mat[d]) (h : IsUnit (L + 1)) : forward (backward L) = L := by
    have h' := backward_unit L h
    rw [← h'.mul_left_inj, forward_mul _ h', ← h.mul_left_inj, add_mul, mul_assoc,
      sub_mul, backward_mul L h, one_mul]
    noncomm_ring

/-!
### B.2. Domains and matrix formulas
-/

/-- A generator lies in the chart domain exactly when the Cayley denominator is invertible. -/
lemma mem_cayleyOpenPartialHomeomorph_source_iff (X : modelSubmodule d) :
    X ∈ (cayleyOpenPartialHomeomorph d).source ↔ IsUnit (1 - (1 / 2 : ℝ) • X.val) := by
  unfold cayleyOpenPartialHomeomorph
  rfl

/-- A Lorentz transformation is in the chart target exactly when it has no eigenvalue `-1`. -/
lemma mem_cayleyOpenPartialHomeomorph_target_iff (L : LorentzGroup d) :
    L ∈ (cayleyOpenPartialHomeomorph d).target ↔ IsUnit (L.val + 1) := by
  unfold cayleyOpenPartialHomeomorph
  rfl

/-- The Lorentz matrix with Cayley coordinate `X` in the chart domain. -/
lemma coe_cayleyOpenPartialHomeomorph_apply {X : modelSubmodule d}
    (h : X ∈ (cayleyOpenPartialHomeomorph d).source) :
    ((cayleyOpenPartialHomeomorph d) X).val =
      (1 + (1 / 2 : ℝ) • X.val) * (1 - (1 / 2 : ℝ) • X.val)⁻¹ :=
  toGroup_val X ((mem_cayleyOpenPartialHomeomorph_source_iff _).mp h)

/-- The generator coordinate of a Lorentz transformation on the chart target. -/
lemma coe_cayleyOpenPartialHomeomorph_symm_apply {L : LorentzGroup d}
    (h : L ∈ (cayleyOpenPartialHomeomorph d).target) :
    ((cayleyOpenPartialHomeomorph d).symm L).val = (2 : ℝ) • ((L.val - 1) * (L.val + 1)⁻¹) :=
  cayleyOpenPartialHomeomorph.coordinates_val d L
    ((mem_cayleyOpenPartialHomeomorph_target_iff _).mp h)

/-- Zero belongs to the domain of the Cayley chart. -/
lemma zero_mem_cayleyOpenPartialHomeomorph_source (d : ℕ) :
    (0 : modelSubmodule d) ∈ (cayleyOpenPartialHomeomorph d).source := by
  rw [mem_cayleyOpenPartialHomeomorph_source_iff, ZeroMemClass.coe_zero, smul_zero, sub_zero]
  exact isUnit_one

/-- The identity belongs to the domain of the inverse Cayley chart. -/
lemma one_mem_cayleyOpenPartialHomeomorph_target (d : ℕ) :
    (1 : LorentzGroup d) ∈ (cayleyOpenPartialHomeomorph d).target :=
  (mem_cayleyOpenPartialHomeomorph_target_iff _).mpr unit_two

/-- The Cayley chart sends zero to the identity. -/
@[simp]
lemma cayleyOpenPartialHomeomorph_zero (d : ℕ) : cayleyOpenPartialHomeomorph d 0 = 1 := by
  apply Subtype.ext
  rw [coe_cayleyOpenPartialHomeomorph_apply (zero_mem_cayleyOpenPartialHomeomorph_source d)]
  simp only [ZeroMemClass.coe_zero, smul_zero, sub_zero, add_zero, one_mul,
    Matrix.inv_eq_right_inv (one_mul (1 : Mat[d]))]
  rfl

/-- The Lorentz matrix depends analytically on the generator within the chart domain. -/
lemma analyticAt_cayleyOpenPartialHomeomorph {X : modelSubmodule d}
    (h : X ∈ (cayleyOpenPartialHomeomorph d).source) :
    AnalyticAt ℝ (fun Y => (cayleyOpenPartialHomeomorph d Y).val) X := by
  have hs := (mem_cayleyOpenPartialHomeomorph_source_iff X).mp h
  apply (cayleyOpenPartialHomeomorph.analytic_forward d X hs).congr
  filter_upwards [(cayleyOpenPartialHomeomorph d).open_source.mem_nhds h] with Y hY
  exact (coe_cayleyOpenPartialHomeomorph_apply hY).symm

/-!
### B.3. Extension to ambient matrices

Varying matrix entries independently can take us off the Lorentz group. To differentiate
the inverse in these directions, we extend it by projecting onto the generator space.
Different projections can give different values off the group but agree on the chart target.
-/

/-- An extension of the inverse Cayley coordinates to real matrices. -/
def cayleyCoordinates (d : ℕ) (A : Mat[d]) : modelSubmodule d :=
  localCayleyCoordinates d A

/-- Real analyticity of the ambient coordinates wherever `A + 1` is invertible. -/
lemma analyticAt_cayleyCoordinates {A : Mat[d]} (h : IsUnit (A + 1)) :
    AnalyticAt ℝ (cayleyCoordinates d) A :=
  cayleyOpenPartialHomeomorph.analyticAt_coordinates d A h

/-- On a Lorentz matrix with no eigenvalue `-1`, the projection leaves the inverse unchanged. -/
lemma cayleyCoordinates_val (L : LorentzGroup d) (h : IsUnit (L.val + 1)) :
    (cayleyCoordinates d L.val).val = (2 : ℝ) • ((L.val - 1) * (L.val + 1)⁻¹) :=
  cayleyOpenPartialHomeomorph.coordinates_val d L h

/-- The inverse uses the ambient extension and gives generator coordinates only on the target. -/
lemma cayleyOpenPartialHomeomorph_symm_eq_cayleyCoordinates (L : LorentzGroup d) :
    (cayleyOpenPartialHomeomorph d).symm L = cayleyCoordinates d L.val := by
  unfold cayleyOpenPartialHomeomorph
  rfl

/-!
## C. The differential at the identity

The unscaled transform has differential `X ↦ 2 • X` at zero. With the factor `1/2`, the curve
with coordinates `-s • K` has the same tangent at zero as the boost of rapidity `s`.
-/

private lemma forward_hasFDerivAt :
    HasFDerivAt (forward (d := d)) (2 • ContinuousLinearMap.id ℝ _) 0 := by
  have e : forward (d := d) = fun X => (1 + X) * Ring.inverse (1 - X) := by
    funext X
    rw [forward, nonsing_inv_eq_ringInverse]
  rw [e]
  have derivative_in_algebra {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
      [CompleteSpace R] :
      HasFDerivAt (fun X : R => (1 + X) * Ring.inverse (1 - X))
        (2 • ContinuousLinearMap.id ℝ R) 0 := by
    have hi : HasFDerivAt (fun X : R => Ring.inverse (1 - X)) (ContinuousLinearMap.id ℝ _) 0 := by
      have hinv : HasFDerivAt Ring.inverse (-mulLeftRight ℝ R 1 1) (1 - 0) := by
        simpa only [sub_zero, inv_one, Units.val_one] using
          (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Rˣ))
      have h := hinv.comp (0 : R) ((hasFDerivAt_id (𝕜 := ℝ) (0 : R)).const_sub 1)
      have e : (-mulLeftRight ℝ R 1 1).comp (-ContinuousLinearMap.id ℝ _) =
          ContinuousLinearMap.id ℝ _ := by
        apply ContinuousLinearMap.ext
        intro X
        change -(1 * -X * 1) = X
        rw [one_mul, mul_one, neg_neg]
      rw [e] at h
      exact h
    have h := ((hasFDerivAt_id (𝕜 := ℝ) (0 : R)).const_add 1).mul' hi
    simpa only [id_eq, add_zero, sub_zero, Ring.inverse_one, MulOpposite.op_one, one_smul,
      two_smul] using! h
  exact derivative_in_algebra (R := Mat[d])

/-- At zero the differential of the Cayley parametrization sends each generator to its matrix. -/
lemma hasFDerivAt_cayleyOpenPartialHomeomorph_zero (d : ℕ) :
    HasFDerivAt (fun X => (cayleyOpenPartialHomeomorph d X).val)
      (modelSubmodule d).subtypeL 0 := by
  let L := (1 / 2 : ℝ) • (modelSubmodule d).subtypeL
  have h : HasFDerivAt (forward (d := d)) (2 • ContinuousLinearMap.id ℝ _) (L 0) := by
    rw [map_zero]
    exact forward_hasFDerivAt
  have hd := h.comp (0 : modelSubmodule d) L.hasFDerivAt
  have e : (2 • ContinuousLinearMap.id ℝ (Mat[d])).comp L = (modelSubmodule d).subtypeL := by
    apply ContinuousLinearMap.ext
    intro X
    rw [two_smul]
    change (1 / 2 : ℝ) • X.val + (1 / 2 : ℝ) • X.val = X.val
    rw [← add_smul, add_halves, one_smul]
  rw [e] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [(cayleyOpenPartialHomeomorph d).open_source.mem_nhds
    (zero_mem_cayleyOpenPartialHomeomorph_source d)] with X hX
  exact coe_cayleyOpenPartialHomeomorph_apply hX

end LorentzGroup
