import OMAStatements.S_mo_461106
import Mathlib
open OMA.S_mo_461106 Set Filter Metric
open scoped BigOperators
private lemma pushCoord {n : ℕ} {f : X n → ℂ} {U : Set (X n)} (ho : IsOpen U) (hu : D n ⊆ U) (hf : DifferentiableOn ℂ f U) {x : X n} (hx : x ∈ D n) (i : Fin n) : ∃ w : ℂ, ‖w‖ = 1 ∧ ‖f x‖ ≤ ‖f (Function.update x i w)‖ := by
  let g := fun w : ℂ => f (Function.update x i w)
  have hd : DifferentiableOn ℂ g (closedBall 0 1) := by
    intro w hw
    have h : Function.update x i w ∈ D n := by
      intro j; by_cases e : j = i
      · subst j; simpa [mem_closedBall] using hw
      · simpa [Function.update_of_ne e] using hx j
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.comp w (hf.differentiableAt (ho.mem_nhds (hu h)))
    apply differentiableAt_pi.mpr
    intro j; by_cases e : j = i
    · subst j; simpa using (differentiableAt_id (𝕜 := ℂ) (x := w))
    · simp only [Function.update_of_ne e]; exact differentiableAt_const _
  have hc := hd.continuousOn
  have hdc : DiffContOnCl ℂ g (closedBall 0 1) := ⟨hd, by simpa [isClosed_closedBall.closure_eq] using hc⟩
  obtain ⟨w,hw,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_closedBall (nonempty_closedBall.mpr (by norm_num)) hdc
  rw [frontier_closedBall _ one_ne_zero] at hw
  refine ⟨w, by simpa [mem_sphere] using hw, ?_⟩
  have H := isMaxOn_iff.mp hm (x i) (by simpa [mem_closedBall,isClosed_closedBall.closure_eq] using hx i)
  simpa [g] using H

theorem OMA.solution : type_of% @OMA.S_mo_461106.main := by
  intro n hn
  constructor
  · refine ⟨fun x hx i => (hx i).le, ?_, ?_⟩
    · have h : T n = ⋂ i : Fin n, {z : X n | ‖z i‖ = 1} := by ext; simp [T]
      rw [h]; exact isClosed_iInter fun i => isClosed_eq (continuous_apply i).norm continuous_const
    · intro f ⟨U,ho,hu,hf⟩ x hx
      have H (s : Finset (Fin n)) : ∃ y ∈ D n, (∀ i ∈ s, ‖y i‖ = 1) ∧ ‖f x‖ ≤ ‖f y‖ := by
        induction s using Finset.induction_on with
        | empty => exact ⟨x,hx,by simp,le_rfl⟩
        | @insert i s hi ih =>
          obtain ⟨y,hy,hs,hl⟩ := ih
          obtain ⟨w,hw,hm⟩ := pushCoord ho hu hf hy i
          refine ⟨Function.update y i w, ?_, ?_, hl.trans hm⟩
          · intro j; by_cases h : j = i
            · subst j; simpa using hw.le
            · simpa [Function.update_of_ne h] using hy j
          · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
            · simpa using hw
            · simpa [Function.update_of_ne (show j ≠ i by grind)] using hs j hj
      obtain ⟨y,_,hy,h⟩ := H Finset.univ
      exact ⟨y,fun i => hy i (by simp),h⟩
  · intro E hE p hp
    change Boundary n E at hE
    let L := fun z : X n => ∑ i, z i / p i
    have hnz (i) : p i ≠ 0 := by have h := hp i; intro e; simp [e] at h
    obtain ⟨y,hy,hm⟩ := hE.2.2 (fun z => Complex.exp (L z)) ⟨univ,isOpen_univ,subset_univ _,by unfold L; fun_prop⟩ p (fun i => (hp i).le)
    simp only [Complex.norm_exp, Real.exp_le_exp, L, Complex.re_sum] at hm
    have hb (i) : (y i / p i).re ≤ 1 := (Complex.re_le_norm _).trans (by simpa [norm_div,hp i] using hE.1 hy i)
    simp [hnz] at hm
    have he (i) : (y i / p i).re = 1 := by
      by_contra h
      have hlt := Finset.sum_lt_sum (s := Finset.univ) (g := fun _ : Fin n => (1:ℝ)) (fun j _ => hb j) ⟨i,by simp,lt_of_le_of_ne (hb i) h⟩
      simp at hlt; linarith
    have eq : y = p := by
      funext i
      have hnrm : ‖y i / p i‖ ≤ 1 := by simpa [norm_div,hp i] using hE.1 hy i
      have hsq := Complex.sq_norm (y i / p i)
      rw [Complex.normSq_apply,he] at hsq
      have him : (y i / p i).im = 0 := by nlinarith [norm_nonneg (y i / p i),sq_nonneg ((y i / p i).im),sq_le_sq₀ (norm_nonneg (y i / p i)) (by norm_num : (0:ℝ) ≤ 1) |>.mpr hnrm]
      have hh : y i / p i = 1 := Complex.ext (he i) him
      simpa using (div_eq_iff (hnz i)).mp hh
    simpa [eq] using hy
