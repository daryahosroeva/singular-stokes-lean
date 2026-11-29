/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Standard Unit Cube and Face Inclusions

Defines the standard unit cube `[0, 1]^n` and affine face inclusions `ι_{i, ε} : ℝ^k → ℝ^{k+1}`.
-/

@[expose] public section

noncomputable section

open Set

namespace SingularStokes

/-- Definition 2.1: standard closed unit `n`-cube `[0, 1]^n` in `ℝ^n`.

Определение 2.1: стандартный замкнутый единичный `n`-мерный куб `[0, 1]^n` в `ℝ^n`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Icc (0 : Fin n → ℝ) 1

/-- Definition 2.1: fixed coordinate value on a face (`1` for `true`, `0` for `false`).

Определение 2.1: значение фиксируемой координаты на грани (`1` для `true`, `0` для `false`). -/
def faceVal (hi : Bool) : ℝ :=
  if hi then 1 else 0

/-- Definition 2.1: affine `(i, hi)`-face inclusion `ι_{i,ε} : ℝ^k → ℝ^{k+1}`.

Определение 2.1: аффинное вложение `(i, hi)`-грани `ι_{i,ε} : ℝ^k → ℝ^{k+1}`. -/
def faceInclusion {k : ℕ} (i : Fin (k + 1)) (hi : Bool) (t : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  i.insertNth (faceVal hi) t

/-- Lemma 2.1 (part 1): the face inclusion `ι_{i,ε}` is smooth (`C^∞`) on `ℝ^k`.

Лемма 2.1 (часть 1): вложение грани `ι_{i,ε}` бесконечно дифференцируемо на `ℝ^k`. -/
theorem faceInclusion_contDiff {k : ℕ} (i : Fin (k + 1)) (hi : Bool) :
    ContDiff ℝ ⊤ (faceInclusion i hi) := by
  refine contDiff_pi.mpr fun j => ?_
  refine i.succAboveCases ?_ ?_ j
  · simpa [faceInclusion] using contDiff_const
  · intro r
    simpa [faceInclusion] using contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin k => ℝ) (i := r)

/-- Lemma 2.1 (part 2): the face inclusion `ι_{i,ε}` maps `I^k` into `I^{k+1}`.

Лемма 2.1 (часть 2): вложение грани `ι_{i,ε}` переводит единичный куб `I^k` в `I^{k+1}`. -/
theorem faceInclusion_mapsTo_unitCube {k : ℕ} (i : Fin (k + 1)) (hi : Bool) :
    MapsTo (faceInclusion i hi) (unitCube k) (unitCube (k + 1)) := by
  intro t ht
  constructor
  · intro j
    refine i.succAboveCases ?_ ?_ j
    · cases hi <;> simp [faceInclusion, faceVal]
    · intro r
      simpa [faceInclusion] using ht.1 r
  · intro j
    refine i.succAboveCases ?_ ?_ j
    · cases hi <;> simp [faceInclusion, faceVal]
    · intro r
      simpa [faceInclusion] using ht.2 r

/-- Lemma 2.2: Fréchet derivative of `ι_{i,ε}` on basis vectors, `Dι_{i,ε}(t) e_j = e_{δ_i(j)}`.

Лемма 2.2: действие производной Фреше вложения грани на базисный вектор `e_j`. -/
theorem fderiv_faceInclusion_apply_single {k : ℕ} (i : Fin (k + 1)) (hi : Bool)
    (t : Fin k → ℝ) (j : Fin k) :
    fderiv ℝ (faceInclusion i hi) t (Pi.single j 1) = Pi.single (i.succAbove j) 1 := by
  let L : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    ContinuousLinearMap.pi fun r =>
      i.succAboveCases 0 (fun m => (ContinuousLinearMap.proj m : (Fin k → ℝ) →L[ℝ] ℝ)) r
  have hEq : faceInclusion i hi = fun x => L x + faceInclusion i hi 0 := by
    funext x
    ext r
    refine i.succAboveCases ?_ ?_ r
    · simp [L, faceInclusion]
    · intro m
      simp [L, faceInclusion]
  have hL : HasFDerivAt (faceInclusion i hi) L t := by
    rw [hEq]
    simpa using L.hasFDerivAt.add (hasFDerivAt_const (faceInclusion i hi 0) t)
  rw [hL.fderiv]
  ext r
  refine i.succAboveCases ?_ ?_ r
  · simp [L, (Fin.succAbove_ne i j).symm]
  · intro m
    simp [L, Pi.single_apply]

/-- Lemma 2.3: cubical face composition identity `ι_{b+1,δ} ∘ ι_{a,ε} = ι_{a,ε} ∘ ι_{b,δ}` for `a
≤ b`.

Лемма 2.3: кубическое тождество композиции граней при `a ≤ b`. -/
theorem faceInclusion_comp_faceInclusion {k : ℕ} {a b : Fin (k + 1)} (hab : a ≤ b)
    (ε δ : Bool) (s : Fin k → ℝ) :
    faceInclusion b.succ δ (faceInclusion a ε s) =
      faceInclusion a.castSucc ε (faceInclusion b δ s) := by
  have h1 : a.castSucc.succAbove b = b.succ := by
    simp only [Fin.succAbove]
    split_ifs with h
    · rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc] at h
      rw [Fin.le_def] at hab
      omega
    · rfl
  have h2 : b.succ.succAbove a = a.castSucc := by
    simp only [Fin.succAbove]
    split_ifs with h
    · rfl
    · exfalso
      apply h
      rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      rw [Fin.le_def] at hab
      omega
  have h3 (m : Fin k) :
      b.succ.succAbove (a.succAbove m) = a.castSucc.succAbove (b.succAbove m) := by
    apply Fin.ext
    simp only [Fin.succAbove]
    split_ifs <;>
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;>
      (have := Fin.le_def.mp hab; omega)
  ext r
  refine b.succ.succAboveCases ?_ ?_ r
  · simp only [faceInclusion, Fin.insertNth_apply_same]
    rw [← h1, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · intro j
    refine a.succAboveCases ?_ ?_ j
    · simp only [faceInclusion, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      rw [h2, Fin.insertNth_apply_same]
    · intro m
      simp only [faceInclusion, Fin.insertNth_apply_succAbove]
      rw [h3 m, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

end SingularStokes

end
