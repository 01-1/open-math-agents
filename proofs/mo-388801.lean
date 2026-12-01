import OMAStatements.S_mo_388801

open scoped BigOperators
open OMA.S_mo_388801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388801.main) := by
  intro hmain
  let E : Finset (Fin 3 → Fin 3) := {id}
  have hmono : ∀ e ∈ E, StrictMono e := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    exact strictMono_id
  have hdeg : ∀ v : Fin 3, (E.filter (fun e => v ∈ Finset.univ.image e)).card = 1 := by
    intro v
    have hfilt : E.filter (fun e => v ∈ Finset.univ.image e) = E := by
      ext e
      simp only [E, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, v, rfl⟩
    rw [hfilt, Finset.card_singleton]
  have hrad : IsRadius E 1 := by
    constructor
    · refine ⟨1, ⟨fun _ => 1, ⟨0, one_ne_zero⟩, fun v => ?_⟩, by simp⟩
      have hfilt : E.filter (fun e => v ∈ Finset.univ.image e) = E := by
        ext e
        simp only [E, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
          true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, v, by simp [h]⟩⟩
      rw [hfilt]
      simp [E]
    · rintro z ⟨x, ⟨v0, hv0⟩, hx⟩
      have heq (v : Fin 3) :
          (∏ j ∈ Finset.univ.filter (fun j : Fin 3 => j ≠ v), x j) = z * x v ^ 2 := by
        have hv := hx v
        have hfilt : E.filter (fun e => v ∈ Finset.univ.image e) = E := by
          ext e
          simp only [E, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
            true_and]
          exact ⟨fun h => h.1, fun h => ⟨h, v, by simp [h]⟩⟩
        rw [hfilt] at hv
        simpa [E] using hv
      have h0 : x 1 * x 2 = z * x 0 ^ 2 := by
        have h := heq 0
        have hf : Finset.univ.filter (fun j : Fin 3 => j ≠ 0) = {1, 2} := by decide
        rw [hf, Finset.prod_pair (by decide)] at h
        exact h
      have h1 : x 0 * x 2 = z * x 1 ^ 2 := by
        have h := heq 1
        have hf : Finset.univ.filter (fun j : Fin 3 => j ≠ 1) = {0, 2} := by decide
        rw [hf, Finset.prod_pair (by decide)] at h
        exact h
      have h2 : x 0 * x 1 = z * x 2 ^ 2 := by
        have h := heq 2
        have hf : Finset.univ.filter (fun j : Fin 3 => j ≠ 2) = {0, 1} := by decide
        rw [hf, Finset.prod_pair (by decide)] at h
        exact h
      by_cases hprod : x 0 * x 1 * x 2 = 0
      · have hz0 : z = 0 := by
          have hz_of : ∀ v : Fin 3, x v ≠ 0 → z * x v ^ 2 = 0 → z = 0 := fun v hv hzv =>
            (mul_eq_zero.mp hzv).resolve_right (pow_ne_zero 2 hv)
          rcases mul_eq_zero.mp hprod with h01 | h2z
          · rcases mul_eq_zero.mp h01 with h0z | h1z
            · fin_cases v0
              · exact absurd h0z hv0
              · exact hz_of 1 hv0 (by rw [← h1, h0z, zero_mul])
              · exact hz_of 2 hv0 (by rw [← h2, h0z, zero_mul])
            · fin_cases v0
              · exact hz_of 0 hv0 (by rw [← h0, h1z, zero_mul])
              · exact absurd h1z hv0
              · exact hz_of 2 hv0 (by rw [← h2, h1z, mul_zero])
          · fin_cases v0
            · exact hz_of 0 hv0 (by rw [← h0, h2z, mul_zero])
            · exact hz_of 1 hv0 (by rw [← h1, h2z, mul_zero])
            · exact absurd h2z hv0
        simp [hz0]
      · have hmul := congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 h1) h2
        have hcube : (z ^ 3 - 1) * (x 0 * x 1 * x 2) ^ 2 = 0 := by
          linear_combination -hmul
        have hz3 : z ^ 3 = 1 := by
          rcases mul_eq_zero.mp hcube with h | h
          · exact sub_eq_zero.mp h
          · exact absurd (sq_eq_zero_iff.mp h) hprod
        have hnorm : ‖z‖ ^ 3 = 1 := by
          rw [← norm_pow, hz3, norm_one]
        by_contra hlt
        push Not at hlt
        have hsq : 1 < ‖z‖ ^ 2 := by nlinarith
        have hcu : 1 < ‖z‖ ^ 3 := by nlinarith
        linarith
  let f : Fin 3 → Fin 3 → ℂ := fun j v => if j = v then 1 else 0
  have hineq := hmain 3 3 1 (by omega) (by omega) E hmono hdeg 1 hrad f
  have hlhs : ‖∑ e ∈ E, ∏ j, f j (e j)‖ = 1 := by
    simp [E, f, Fin.prod_univ_three]
  have hL2 (j : Fin 3) : UniformL2 (f j) = Real.sqrt (1 / 3) := by
    fin_cases j <;> simp [UniformL2, f, Fin.sum_univ_three]
  have hrhs : (3 : ℝ) * ∏ j : Fin 3, UniformL2 (f j) = Real.sqrt (1 / 3) := by
    rw [Fin.prod_univ_three, hL2 0, hL2 1, hL2 2]
    have hsq : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 :=
      Real.mul_self_sqrt (by norm_num)
    calc
      (3 : ℝ) * (Real.sqrt (1 / 3) * Real.sqrt (1 / 3) * Real.sqrt (1 / 3))
          = 3 * (1 / 3) * Real.sqrt (1 / 3) := by rw [hsq]; ring
      _ = Real.sqrt (1 / 3) := by ring
  norm_num at hineq
  rw [hlhs, hrhs] at hineq
  have hlt : Real.sqrt (1 / 3) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith
