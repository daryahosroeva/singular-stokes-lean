/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import SingularStokes.Faces
import SingularStokes.Pullback
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
/-!
# SingularCube

Module `SingularCube` of `SingularStokes`.
-/

noncomputable section

open Set MeasureTheory

namespace SingularStokes

/-- Дифференцируемый сингулярный k-мерный куб в открытом множестве A ⊆ ℝ^m (по Спиваку). -/
@[ext]
structure SmoothSingularCube (k m : ℕ) (A : Set (Fin m → ℝ)) where
  toFun : (Fin k → ℝ) → (Fin m → ℝ)
  exists_open_nbhd :
    ∃ U : Set (Fin k → ℝ),
      IsOpen U ∧ unitCube k ⊆ U ∧ ContDiffOn ℝ ⊤ toFun U ∧ MapsTo toFun U A

/-- (i, hi)-грань сингулярного (k+1)-мерного куба: σ_{(i,hi)} = σ ∘ ι_{i,hi}. -/
def singularFace {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube (k + 1) m A) (i : Fin (k + 1)) (hi : Bool) :
    SmoothSingularCube k m A where
  toFun := σ.toFun ∘ faceInclusion i hi
  exists_open_nbhd := by
    rcases σ.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, hmap⟩
    refine ⟨faceInclusion i hi ⁻¹' U, ?_, ?_, ?_, ?_⟩
    · exact hU.preimage (faceInclusion_contDiff i hi).continuous
    · exact fun t ht => hsub (faceInclusion_mapsTo_unitCube i hi ht)
    · exact hsmooth.comp (faceInclusion_contDiff i hi).contDiffOn (mapsTo_preimage _ _)
    · intro t ht
      exact hmap ht

/-- Интеграл k-формы ω по сингулярному k-мерному кубу σ. -/
def integrateCube {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube k m A) (ω : DiffForm k m) : ℝ :=
  ∫ x in unitCube k, pullbackForm σ.toFun ω x (fun j => Pi.single j 1)

/-- Лемма 4.1: согласование обратного образа на гранях (Face Matching). -/
theorem face_matching {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube (k + 1) m A) (ω : DiffForm k m)
    (i : Fin (k + 1)) (hi : Bool) {t : Fin k → ℝ} (ht : t ∈ unitCube k) :
    pullbackForm σ.toFun ω (faceInclusion i hi t) (fun j => Pi.single (i.succAbove j) 1) =
      pullbackForm (singularFace σ i hi).toFun ω t (fun j => Pi.single j 1) := by
  rcases σ.exists_open_nbhd with ⟨U, hU, hsub, hsmooth, _⟩
  have hmem : faceInclusion i hi t ∈ U := hsub (faceInclusion_mapsTo_unitCube i hi ht)
  have hσ : DifferentiableAt ℝ σ.toFun (faceInclusion i hi t) :=
    (hsmooth.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
  have hι : DifferentiableAt ℝ (faceInclusion i hi) t :=
    ((faceInclusion_contDiff i hi).differentiable (by simp)).differentiableAt
  simp only [pullbackForm, singularFace,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [fderiv_comp t hσ hι, ContinuousLinearMap.comp_apply, fderiv_faceInclusion_apply_single]

end SingularStokes

end
