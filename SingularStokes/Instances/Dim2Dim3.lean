/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import SingularStokes.BoxStokes

/-!
# Dim2Dim3

Coordinate formulas for `extDeriv` in dimensions `2` (Green's theorem) and `3`.
-/

noncomputable section

open Set

namespace SingularStokes

/-- Предложение 5.2 (размерность 2): формула Грина для 1-формы на открытом A ⊆ ℝ². -/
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

/-- Предложение 5.2 (размерность 3): координатная формула dω для 2-формы на открытом A ⊆ ℝ³. -/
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

end SingularStokes
end