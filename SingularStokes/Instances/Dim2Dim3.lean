/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import SingularStokes.Pullback
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
import SingularStokes.BoxStokes

/-!
# Dim2Dim3

Coordinate formulas for `extDeriv` and explicit form constructors in dimensions `2` and `3`.
-/

@[expose] public section

noncomputable section

open Set

namespace SingularStokes

/-- Формула Грина для 1-формы на открытом A ⊆ ℝ². -/
theorem extDeriv_dim2 {A : Set (Fin 2 → ℝ)} (hA : IsOpen A)
    {η : DiffForm 1 2} (hη : ContDiffOn ℝ ⊤ η A) {x : Fin 2 → ℝ} (hx : x ∈ A) :
    extDeriv η x (fun j => Pi.single j 1) =
      fderiv ℝ (fun y => η y (fun _ => Pi.single 1 1)) x (Pi.single 0 1) -
      fderiv ℝ (fun y => η y (fun _ => Pi.single 0 1)) x (Pi.single 1 1) := by
  rw [extDeriv_eq_div hA hη hx, Fin.sum_univ_two]
  have h0 : divField η 0 = fun y => η y (fun _ => Pi.single 1 1) := by
    funext y
    simp only [divField, Fin.val_zero, pow_zero, one_mul]
    congr 1
    funext j
    fin_cases j
    rfl
  have h1 : divField η 1 = fun y => -(η y (fun _ => Pi.single 0 1)) := by
    funext y
    simp only [divField, Fin.val_one, pow_one, neg_mul, one_mul]
    congr 2
    funext j
    fin_cases j
    rfl
  rw [h0, h1]
  have hn : (fun y : Fin 2 → ℝ => -(η y (fun _ => Pi.single 0 1))) =
      -(fun y : Fin 2 → ℝ => η y (fun _ => Pi.single 0 1)) := rfl
  rw [hn, fderiv_neg]
  simp [sub_eq_add_neg]

/-- Координатная формула dω для 2-формы на открытом A ⊆ ℝ³. -/
theorem extDeriv_dim3 {A : Set (Fin 3 → ℝ)} (hA : IsOpen A)
    {ω : DiffForm 2 3} (hω : ContDiffOn ℝ ⊤ ω A) {x : Fin 3 → ℝ} (hx : x ∈ A) :
    extDeriv ω x (fun j => Pi.single j 1) =
      fderiv ℝ (fun y => ω y ![Pi.single 1 1, Pi.single 2 1]) x (Pi.single 0 1) -
      fderiv ℝ (fun y => ω y ![Pi.single 0 1, Pi.single 2 1]) x (Pi.single 1 1) +
      fderiv ℝ (fun y => ω y ![Pi.single 0 1, Pi.single 1 1]) x (Pi.single 2 1) := by
  rw [extDeriv_eq_div hA hω hx, Fin.sum_univ_three]
  have h0 : divField ω 0 = fun y => ω y ![Pi.single 1 1, Pi.single 2 1] := by
    funext y
    simp only [divField, Fin.val_zero, pow_zero, one_mul]
    congr 1
    funext j
    fin_cases j <;> rfl
  have h1 : divField ω 1 = fun y => -(ω y ![Pi.single 0 1, Pi.single 2 1]) := by
    funext y
    simp only [divField, Fin.val_one, pow_one, neg_mul, one_mul]
    congr 2
    funext j
    fin_cases j <;> rfl
  have h2 : divField ω 2 = fun y => ω y ![Pi.single 0 1, Pi.single 1 1] := by
    funext y
    simp only [divField, Fin.val_two, even_two, Even.neg_pow, one_pow, one_mul]
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [h0, h1, h2]
  have hn : (fun y : Fin 3 → ℝ => -(ω y ![Pi.single 0 1, Pi.single 2 1])) =
      -(fun y : Fin 3 → ℝ => ω y ![Pi.single 0 1, Pi.single 2 1]) := rfl
  rw [hn, fderiv_neg]
  simp [sub_eq_add_neg]

/-- Конструктор 1-формы `P dx + Q dy` на ℝ². -/
def mkForm1_dim2 (P Q : (Fin 2 → ℝ) → ℝ) : DiffForm 1 2 :=
  fun x => P x • basisAlt ![0] + Q x • basisAlt ![1]

/-- Значение построенной 1-формы на ℝ². -/
theorem mkForm1_dim2_apply (P Q : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ)
    (v : Fin 1 → (Fin 2 → ℝ)) :
    mkForm1_dim2 P Q x v = P x * v 0 0 + Q x * v 0 1 := by
  simp [mkForm1_dim2, basisAlt_apply]

/-- Гладкость построенной 1-формы. -/
theorem mkForm1_dim2_contDiffOn {A : Set (Fin 2 → ℝ)} {P Q : (Fin 2 → ℝ) → ℝ}
    (hP : ContDiffOn ℝ ⊤ P A) (hQ : ContDiffOn ℝ ⊤ Q A) :
    ContDiffOn ℝ ⊤ (mkForm1_dim2 P Q) A :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight (basisAlt (d := 2) ![0])).contDiff.comp_contDiffOn
    hP).add
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (basisAlt (d := 2) ![1])).contDiff.comp_contDiffOn
      hQ)

/-- Явная формула внешнего дифференциала для `P dx + Q dy` на открытом A ⊆ ℝ². -/
theorem extDeriv_mkForm1_dim2 {A : Set (Fin 2 → ℝ)} (hA : IsOpen A)
    {P Q : (Fin 2 → ℝ) → ℝ} (hP : ContDiffOn ℝ ⊤ P A) (hQ : ContDiffOn ℝ ⊤ Q A)
    {x : Fin 2 → ℝ} (hx : x ∈ A) :
    extDeriv (mkForm1_dim2 P Q) x (fun j => Pi.single j 1) =
      fderiv ℝ Q x (Pi.single 0 1) - fderiv ℝ P x (Pi.single 1 1) := by
  rw [extDeriv_dim2 hA (mkForm1_dim2_contDiffOn hP hQ) hx]
  have h0 : (fun y => mkForm1_dim2 P Q y (fun _ => Pi.single 1 1)) = Q := by
    funext y; simp [mkForm1_dim2_apply]
  have h1 : (fun y => mkForm1_dim2 P Q y (fun _ => Pi.single 0 1)) = P := by
    funext y; simp [mkForm1_dim2_apply]
  rw [h0, h1]

/-- Конструктор 2-формы `P dy∧dz + Q dz∧dx + R dx∧dy` на ℝ³. -/
def mkForm2_dim3 (P Q R : (Fin 3 → ℝ) → ℝ) : DiffForm 2 3 :=
  fun x => P x • basisAlt ![1, 2] + Q x • basisAlt ![2, 0] + R x • basisAlt ![0, 1]

/-- Значение построенной 2-формы на ℝ³. -/
theorem mkForm2_dim3_apply (P Q R : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ)
    (v : Fin 2 → (Fin 3 → ℝ)) :
    mkForm2_dim3 P Q R x v =
      P x * (v 0 1 * v 1 2 - v 0 2 * v 1 1) +
      Q x * (v 0 2 * v 1 0 - v 0 0 * v 1 2) +
      R x * (v 0 0 * v 1 1 - v 0 1 * v 1 0) := by
  simp [mkForm2_dim3, basisAlt_apply, Matrix.det_fin_two]

/-- Гладкость построенной 2-формы. -/
theorem mkForm2_dim3_contDiffOn {A : Set (Fin 3 → ℝ)} {P Q R : (Fin 3 → ℝ) → ℝ}
    (hP : ContDiffOn ℝ ⊤ P A) (hQ : ContDiffOn ℝ ⊤ Q A) (hR : ContDiffOn ℝ ⊤ R A) :
    ContDiffOn ℝ ⊤ (mkForm2_dim3 P Q R) A :=
  ((((ContinuousLinearMap.id ℝ ℝ).smulRight (basisAlt (d := 3) ![1, 2])).contDiff.comp_contDiffOn
      hP).add
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (basisAlt (d := 3) ![2, 0])).contDiff.comp_contDiffOn
      hQ)).add
    (((ContinuousLinearMap.id ℝ ℝ).smulRight (basisAlt (d := 3) ![0, 1])).contDiff.comp_contDiffOn
      hR)

/-- Явная формула внешнего дифференциала (дивергенции) для `P dy∧dz + Q dz∧dx + R dx∧dy` в ℝ³. -/
theorem extDeriv_mkForm2_dim3 {A : Set (Fin 3 → ℝ)} (hA : IsOpen A)
    {P Q R : (Fin 3 → ℝ) → ℝ}
    (hP : ContDiffOn ℝ ⊤ P A) (hQ : ContDiffOn ℝ ⊤ Q A) (hR : ContDiffOn ℝ ⊤ R A)
    {x : Fin 3 → ℝ} (hx : x ∈ A) :
    extDeriv (mkForm2_dim3 P Q R) x (fun j => Pi.single j 1) =
      fderiv ℝ P x (Pi.single 0 1) + fderiv ℝ Q x (Pi.single 1 1) +
      fderiv ℝ R x (Pi.single 2 1) := by
  rw [extDeriv_dim3 hA (mkForm2_dim3_contDiffOn hP hQ hR) hx]
  have h0 : (fun y => mkForm2_dim3 P Q R y ![Pi.single 1 1, Pi.single 2 1]) = P := by
    funext y; simp [mkForm2_dim3_apply, Fin.ext_iff]
  have h1 : (fun y => mkForm2_dim3 P Q R y ![Pi.single 0 1, Pi.single 2 1]) = -Q := by
    funext y; simp [mkForm2_dim3_apply, Fin.ext_iff]
  have h2 : (fun y => mkForm2_dim3 P Q R y ![Pi.single 0 1, Pi.single 1 1]) = R := by
    funext y; simp [mkForm2_dim3_apply, Fin.ext_iff]
  rw [h0, h1, h2, fderiv_neg]
  simp

end SingularStokes

end
