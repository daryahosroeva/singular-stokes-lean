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
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# BoxStokes

Expresses `extDeriv` as the divergence of `divField` and proves Stokes' theorem
on the standard unit cube `[0, 1]^{k+1}` via Mathlib's divergence theorem.
-/

@[expose] public section

noncomputable section

open Set Finset MeasureTheory

namespace SingularStokes

/-- Definition 4.1: divergence vector field `F_i(x) = (-1)^i · η(x)(e_{δ_i(0)}, ...,
e_{δ_i(k-1)})`.

Определение 4.1: векторное поле дивергенции `F_i(x) = (-1)^i · η(x)(e_{δ_i(0)}, ...,
e_{δ_i(k-1)})`. -/
def divField {k : ℕ} (η : DiffForm k (k + 1)) (i : Fin (k + 1)) (x : Fin (k + 1) → ℝ) : ℝ :=
  (-1 : ℝ) ^ (i : ℕ) * η x (fun j => Pi.single (i.succAbove j) 1)

/-- Непрерывный линейный функционал вычисления k-формы с чередующимся знаком на i-й грани. -/
private def divFieldCLM {k : ℕ} (i : Fin (k + 1)) :
    ((Fin (k + 1) → ℝ) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  ((-1 : ℝ) ^ (i : ℕ)) • evalAltCLM (fun j => Pi.single (i.succAbove j) 1)

private lemma divField_eq_comp {k : ℕ} (η : DiffForm k (k + 1)) (i : Fin (k + 1)) :
    divField η i = fun x => divFieldCLM i (η x) := by
  funext x
  simp [divField, divFieldCLM, smul_eq_mul]

private lemma divField_contDiffOn {k : ℕ} {U : Set (Fin (k + 1) → ℝ)}
    {η : DiffForm k (k + 1)} (hη : ContDiffOn ℝ ⊤ η U) (i : Fin (k + 1)) :
    ContDiffOn ℝ ⊤ (divField η i) U := by
  rw [divField_eq_comp]
  exact (divFieldCLM i).contDiff.comp_contDiffOn hη

/-- Lemma 4.1: representation of the exterior derivative `(dη)(x)(e_0, ..., e_k)` as `div F(x)`.

Лемма 4.1: представление внешнего дифференциала как дивергенции поля `divField`. -/
theorem extDeriv_eq_div {k : ℕ} {U : Set (Fin (k + 1) → ℝ)} (hU : IsOpen U)
    {η : DiffForm k (k + 1)} (hη : ContDiffOn ℝ ⊤ η U)
    {x : Fin (k + 1) → ℝ} (hx : x ∈ U) :
    extDeriv η x (fun j => Pi.single j 1) =
      ∑ i : Fin (k + 1), fderiv ℝ (divField η i) x (Pi.single i 1) := by
  have hη_diff : DifferentiableAt ℝ η x :=
    (hη.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  unfold extDeriv
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp : HasFDerivAt (divField η i) ((divFieldCLM i).comp (fderiv ℝ η x)) x := by
    rw [divField_eq_comp]
    exact (divFieldCLM i).hasFDerivAt.comp x hη_diff.hasFDerivAt
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, divFieldCLM, smul_apply,
    evalAltCLM_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

/-- Theorem 4.1: Stokes' theorem on the standard unit cube `I^{k+1}` via the divergence theorem.

Теорема 4.1: теорема Стокса на стандартном единичном кубе `I^{k+1}`. -/
theorem stokes_std_cube {k : ℕ} {U : Set (Fin (k + 1) → ℝ)}
    (hU : IsOpen U) (hsub : unitCube (k + 1) ⊆ U)
    {η : DiffForm k (k + 1)} (hη : ContDiffOn ℝ ⊤ η U) :
    ∫ x in unitCube (k + 1), extDeriv η x (fun j => Pi.single j 1) =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        ∫ t in unitCube k,
          (η (faceInclusion i true t) - η (faceInclusion i false t))
            (fun j => Pi.single (i.succAbove j) 1) := by
  have hdiv_eq :
      ∫ x in unitCube (k + 1), extDeriv η x (fun j => Pi.single j 1) =
        ∫ x in unitCube (k + 1),
          ∑ i : Fin (k + 1), fderiv ℝ (divField η i) x (Pi.single i 1) :=
    setIntegral_congr_fun measurableSet_Icc fun x hx => extDeriv_eq_div hU hη (hsub hx)
  rw [hdiv_eq]
  have hc (i : Fin (k + 1)) : ContinuousOn (divField η i) (unitCube (k + 1)) :=
    (divField_contDiffOn hη i).continuousOn.mono hsub
  have hd : ∀ x ∈ (Set.pi univ fun _ : Fin (k + 1) => Ioo (0 : ℝ) 1) \ ∅,
      ∀ i : Fin (k + 1), HasFDerivAt (divField η i) (fderiv ℝ (divField η i) x) x := by
    intro x hx i
    have hxIcc : x ∈ unitCube (k + 1) :=
      ⟨fun j => le_of_lt (hx.1 j trivial).1, fun j => le_of_lt (hx.1 j trivial).2⟩
    exact ((divField_contDiffOn hη i).contDiffAt (hU.mem_nhds (hsub hxIcc))).differentiableAt
      (by simp) |>.hasFDerivAt
  have hi : IntegrableOn
      (fun x => ∑ i : Fin (k + 1), fderiv ℝ (divField η i) x (Pi.single i 1))
      (unitCube (k + 1)) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    have hsum_smooth : ContDiffOn ℝ ⊤
        (fun x => ∑ i : Fin (k + 1), fderiv ℝ (divField η i) x (Pi.single i 1)) U := by
      refine ContDiffOn.sum fun i _ => ?_
      have hf' : ContDiffOn ℝ ⊤ (fderiv ℝ (divField η i)) U :=
        (divField_contDiffOn hη i).fderiv_of_isOpen hU (by simp)
      exact hf'.clm_apply contDiffOn_const
    exact hsum_smooth.continuousOn.mono hsub
  have hstokes := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
    (0 : Fin (k + 1) → ℝ) 1 (fun _ => zero_le_one)
    (divField η) (fun i x => fderiv ℝ (divField η i) x)
    ∅ countable_empty hc hd hi
  rw [show Icc (0 : Fin (k + 1) → ℝ) 1 = unitCube (k + 1) from rfl] at hstokes
  rw [hstokes]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp0 : (0 : Fin (k + 1) → ℝ) ∘ i.succAbove = 0 := rfl
  have hcomp1 : (1 : Fin (k + 1) → ℝ) ∘ i.succAbove = 1 := rfl
  rw [hcomp0, hcomp1]
  change (∫ t in unitCube k, divField η i (faceInclusion i true t)) -
      (∫ t in unitCube k, divField η i (faceInclusion i false t)) = _
  simp only [divField, integral_const_mul]
  rw [← mul_sub]
  congr 1
  have hint (b : Bool) : IntegrableOn
      (fun t => η (faceInclusion i b t) (fun j => Pi.single (i.succAbove j) 1)) (unitCube k) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    have hη_cont : ContinuousOn (fun x => η x (fun j => Pi.single (i.succAbove j) 1)) U :=
      (evalAltCLM (fun j => Pi.single (i.succAbove j) 1)).continuous.comp_continuousOn
        hη.continuousOn
    exact hη_cont.comp (faceInclusion_contDiff i b).continuous.continuousOn
      fun t ht => hsub (faceInclusion_mapsTo_unitCube i b ht)
  rw [← integral_sub (hint true) (hint false)]
  rfl

end SingularStokes

end
