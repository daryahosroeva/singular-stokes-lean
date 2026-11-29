/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
module

public import SingularStokes.StandardCube
public import SingularStokes.Pullback
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# SingularCube

Smooth singular `k`-cubes on an open subset `A ⊆ ℝ^m`, their faces,
cube integration, face matching, and local congruence of cube integrals.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace SingularStokes

/-- Definition 5.1: open unit `n`-cube `(0, 1)^n` in `ℝ^n`.

Определение 5.1: открытый единичный `n`-мерный куб `(0, 1)^n` в `ℝ^n`. -/
def openUnitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi univ fun _ => Ioo (0 : ℝ) 1

/-- Lemma 5.1: inclusion of the open unit cube `(0, 1)^n` into `[0, 1]^n`.

Лемма 5.1: включение открытого куба `(0, 1)^n` в замкнутый куб `[0, 1]^n`. -/
theorem openUnitCube_subset_unitCube (n : ℕ) : openUnitCube n ⊆ unitCube n := fun _ hx =>
  ⟨fun i => le_of_lt (hx i trivial).1, fun i => le_of_lt (hx i trivial).2⟩

/-- Lemma 5.1: the boundary of `[0, 1]^n` has Lebesgue measure zero (`(0, 1)^n =ᵐ [0, 1]^n`).

Лемма 5.1: граница единичного куба имеет нулевую меру Лебега: `(0, 1)^n =ᵐ [0, 1]^n`. -/
theorem openUnitCube_ae_eq_unitCube (n : ℕ) :
    openUnitCube n =ᵐ[volume] unitCube n := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr (openUnitCube_subset_unitCube n)], ?_⟩
  have hcover : unitCube n \ openUnitCube n ⊆
      ⋃ i : Fin n, Set.pi univ fun j => if j = i then ({0, 1} : Set ℝ) else Icc (0 : ℝ) 1 := by
    intro x ⟨hx_icc, hx_not_ioo⟩
    have hex : ∃ i : Fin n, x i ∉ Ioo (0 : ℝ) 1 := by
      by_contra hall
      push Not at hall
      exact hx_not_ioo fun i _ => hall i
    rcases hex with ⟨i, hi⟩
    refine mem_iUnion.mpr ⟨i, fun j _ => ?_⟩
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, mem_insert_iff, mem_singleton_iff]
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hi
      rcases hi with h | h
      · exact Or.inl (le_antisymm h (hx_icc.1 j))
      · exact Or.inr (le_antisymm (hx_icc.2 j) h)
    · simp only [hji, ↓reduceIte, Set.mem_Icc]
      exact ⟨hx_icc.1 j, hx_icc.2 j⟩
  refine measure_mono_null hcover (measure_iUnion_null fun i => ?_)
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [↓reduceIte]
  exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume

/-- Definition 5.1: smooth singular `k`-cube in `A ⊆ ℝ^m` (in the sense of Spivak).

Определение 5.1: дифференцируемый сингулярный `k`-мерный куб в `A ⊆ ℝ^m` (по Спиваку). -/
@[ext]
structure SmoothSingularCube (k m : ℕ) (A : Set (Fin m → ℝ)) where
  toFun : (Fin k → ℝ) → (Fin m → ℝ)
  exists_open_nbhd :
    ∃ U : Set (Fin k → ℝ),
      IsOpen U ∧ unitCube k ⊆ U ∧ ContDiffOn ℝ ⊤ toFun U ∧ MapsTo toFun U A

/-- Definition 5.1: `(i, hi)`-face of a singular `(k+1)`-cube, `σ_{(i,hi)} = σ ∘ ι_{i,hi}`.

Определение 5.1: `(i, hi)`-грань сингулярного `(k+1)`-мерного куба: `σ_{(i,hi)} = σ ∘
ι_{i,hi}`. -/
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

/-- Definition 5.1: integral `∫_σ ω` of a `k`-form `ω` over a singular `k`-cube `σ`.

Определение 5.1: интеграл `k`-формы `ω` по сингулярному `k`-мерному кубу `σ`. -/
def integrateCube {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ : SmoothSingularCube k m A) (ω : DiffForm k m) : ℝ :=
  ∫ x in unitCube k, pullbackForm σ.toFun ω x (fun j => Pi.single j 1)

/-- Lemma 5.2: local congruence of cube integrals when two cubes agree on an open set `V ⊇ (0,
1)^k`.

Лемма 5.2: локальное совпадение интегралов двух кубов, совпадающих на открытом `V ⊇ (0, 1)^k`. -/
theorem integrateCube_congr {k m : ℕ} {A : Set (Fin m → ℝ)}
    (σ₁ σ₂ : SmoothSingularCube k m A) (ω : DiffForm k m)
    {V : Set (Fin k → ℝ)} (hV : IsOpen V) (hsub : openUnitCube k ⊆ V)
    (heq : EqOn σ₁.toFun σ₂.toFun V) :
    integrateCube σ₁ ω = integrateCube σ₂ ω := by
  unfold integrateCube
  rw [← setIntegral_congr_set (openUnitCube_ae_eq_unitCube k),
    ← setIntegral_congr_set (openUnitCube_ae_eq_unitCube k)]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun x hx => ?_
  have hxV : x ∈ V := hsub hx
  have hfx : σ₁.toFun x = σ₂.toFun x := heq hxV
  have h_ev : σ₁.toFun =ᶠ[𝓝 x] σ₂.toFun :=
    Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  have hdf : fderiv ℝ σ₁.toFun x = fderiv ℝ σ₂.toFun x := h_ev.fderiv_eq
  simp only [pullbackForm, hfx, hdf]

/-- Lemma 5.3 (Face Matching): compatibility of pullbacks along the `(i, hi)`-face inclusion.

Лемма 5.3: согласование обратного образа на гранях (Face Matching). -/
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
