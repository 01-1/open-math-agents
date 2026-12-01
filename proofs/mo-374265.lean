import OMAStatements.S_mo_374265
import Mathlib

open OMA.S_mo_374265

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374265.main) := by
  intro H
  let F : (Fin 1 → ℂ) → ℂ := fun z => z 0 * z 0
  let f : Fin 1 → (Fin 1 → ℂ) → ℂ := fun _ z => z 0
  let g : Fin 1 → (Fin 1 → ℂ) → ℂ := fun _ z => 4 + F z
  let S := region Set.univ f g
  let p : ℝ → Fin 1 → ℂ := fun t _ => (t : ℂ) * Complex.I
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hK := (isCompact_Icc (α := ℝ) (a := -2) (b := 2)).image hp
  have hsub : S ⊆ p '' Set.Icc (-2) 2 := by
    intro z hz
    have hr : (z 0).re = 0 := hz.2.1 0
    have hg : 0 < ((4 : ℂ) + z 0 * z 0).re := hz.2.2 0
    simp [Complex.mul_re, hr] at hg
    refine ⟨(z 0).im, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    funext i
    fin_cases i
    apply Complex.ext <;> simp [p, Complex.mul_re, Complex.mul_im, hr]
  have hc := closure_minimal hsub hK.isClosed
  have hcomp : IsCompact (closure S) := hK.of_isClosed_subset isClosed_closure hc
  have hzero : p 0 ∈ S := by norm_num [S, region, f, g, F, p]
  have hone : p 1 ∈ S := by norm_num [S, region, f, g, F, p, Complex.mul_re]
  have hmax : ∀ z ∈ closure S, (F z).re ≤ (F (p 0)).re := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := hc hz
    simp [F, p, Complex.mul_re, Complex.mul_im, mul_self_nonneg]
  have hd : Differentiable ℂ (fun z : Fin 1 → ℂ => z 0) := differentiable_apply _
  have hg : ∀ j, DifferentiableOn ℂ (g j) Set.univ := by
    intro j
    dsimp [g,F]
    fun_prop
  have he := H 1 (by decide) Set.univ isOpen_univ F (hd.mul hd).differentiableOn 1 1 f g
    (fun _ => hd.differentiableOn) hg
    (Set.subset_univ _) hcomp (p 0) hzero hmax (p 1) (subset_closure hone)
  norm_num [F, p, Complex.mul_re] at he
