import OMAStatements.S_mo_261315
import Mathlib

open OMA.S_mo_261315 Module

private lemma mul_prod_not_mem {n : ℕ} {S : Type} [AddCommGroup S] [Module ℂ S]
    (E : Fin n → Module.End ℂ S)
    (hanti : ∀ i j, i ≠ j → E i * E j = -(E j * E i))
    (k : Fin n) :
    ∀ l : List (Fin n), k ∉ l →
      E k * (l.map E).prod = (-1 : ℂ) ^ l.length • ((l.map E).prod * E k) := by
  intro l hk
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hk
    have h1 := hanti k a hk.1
    have h2 := ih hk.2
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc E k * (E a * (l.map E).prod)
        = (E k * E a) * (l.map E).prod := (mul_assoc _ _ _).symm
      _ = -(E a * E k) * (l.map E).prod := by rw [h1]
      _ = -(E a * (E k * (l.map E).prod)) := by rw [neg_mul, mul_assoc]
      _ = -(E a * ((-1 : ℂ) ^ l.length • ((l.map E).prod * E k))) := by rw [h2]
      _ = (-1 : ℂ) ^ (l.length + 1) • ((E a * (l.map E).prod) * E k) := by
        rw [mul_smul_comm, ← neg_smul, pow_succ, mul_neg_one, mul_assoc]

private lemma mul_prod_mem {n : ℕ} {S : Type} [AddCommGroup S] [Module ℂ S]
    (E : Fin n → Module.End ℂ S)
    (hanti : ∀ i j, i ≠ j → E i * E j = -(E j * E i))
    (k : Fin n) :
    ∀ l : List (Fin n), l.Nodup → k ∈ l →
      E k * (l.map E).prod = (-1 : ℂ) ^ (l.length - 1) • ((l.map E).prod * E k) := by
  intro l hnd hk
  induction l with
  | nil => simp at hk
  | cons a l ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · have h2 := mul_prod_not_mem E hanti k l hnd.1
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
      calc E k * (E k * (l.map E).prod)
          = E k * ((-1 : ℂ) ^ l.length • ((l.map E).prod * E k)) := by rw [h2]
        _ = (-1 : ℂ) ^ l.length • ((E k * (l.map E).prod) * E k) := by
          rw [mul_smul_comm, mul_assoc]
    · have hne : k ≠ a := fun h => hnd.1 (h ▸ hk)
      have h1 := hanti k a hne
      have h2 := ih hnd.2 hk
      have hlen : 1 ≤ l.length := List.length_pos_of_mem hk
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
      have hexp : l.length = (l.length - 1) + 1 := (Nat.sub_add_cancel hlen).symm
      calc E k * (E a * (l.map E).prod)
          = (E k * E a) * (l.map E).prod := (mul_assoc _ _ _).symm
        _ = -(E a * E k) * (l.map E).prod := by rw [h1]
        _ = -(E a * (E k * (l.map E).prod)) := by rw [neg_mul, mul_assoc]
        _ = -(E a * ((-1 : ℂ) ^ (l.length - 1) • ((l.map E).prod * E k))) := by rw [h2]
        _ = (-1 : ℂ) ^ ((l.length - 1) + 1) • ((E a * (l.map E).prod) * E k) := by
          rw [mul_smul_comm, ← neg_smul, pow_succ, mul_neg_one, mul_assoc]
        _ = (-1 : ℂ) ^ l.length • ((E a * (l.map E).prod) * E k) := by rw [← hexp]

private lemma trace_eq_zero_of_anticomm {S : Type} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    (A P : Module.End ℂ S) (hA : A * A = 1) (hanti : A * P = -(P * A)) :
    LinearMap.trace ℂ S P = 0 := by
  have hP : P = -(A * (P * A)) := by
    calc P = 1 * P := (one_mul P).symm
      _ = (A * A) * P := by rw [hA]
      _ = A * (A * P) := mul_assoc _ _ _
      _ = A * (-(P * A)) := by rw [hanti]
      _ = -(A * (P * A)) := mul_neg _ _
  have htr : LinearMap.trace ℂ S P = - LinearMap.trace ℂ S P := by
    conv_lhs => rw [hP]
    rw [map_neg, LinearMap.trace_mul_comm, mul_assoc, hA, mul_one]
  have h2 : (2 : ℂ) * LinearMap.trace ℂ S P = 0 := by linear_combination htr
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_261315.main := by
  intro n S _ _ _ _ E hsq hanti hIrr l hnd r Γ hΓ2 t d
  split_ifs with hl hcond
  · subst hl
    simp [t, Γ, d, LinearMap.trace_one]
  · have hex : ∃ k : Fin n, E k * (l.map E).prod = -((l.map E).prod * E k) := by
      by_cases hev : Even l.length
      · rcases List.exists_mem_of_ne_nil l hl with ⟨k, hk⟩
        have hmul := mul_prod_mem E hanti k l hnd hk
        have hlen : 1 ≤ l.length := List.length_pos_of_mem hk
        have hodd : Odd (l.length - 1) := by
          obtain ⟨m, hm⟩ := hev
          refine ⟨m - 1, ?_⟩
          omega
        rw [hodd.neg_one_pow, neg_one_smul] at hmul
        exact ⟨k, hmul⟩
      · have hodd : Odd l.length := Nat.not_even_iff_odd.mp hev
        rcases hcond with ⟨k, hk⟩ | hev'
        · have hmul := mul_prod_not_mem E hanti k l hk
          rw [hodd.neg_one_pow, neg_one_smul] at hmul
          exact ⟨k, hmul⟩
        · exact absurd hev' hev
    rcases hex with ⟨k, hk⟩
    have htr0 : LinearMap.trace ℂ S (l.map E).prod = 0 :=
      trace_eq_zero_of_anticomm (E k) (l.map E).prod (hsq k) hk
    simp [t, Γ, htr0]
  · push Not at hcond
    rcases hcond with ⟨hmem, hev⟩
    have hodd : Odd l.length := Nat.not_even_iff_odd.mp hev
    have hcomm : ∀ i : Fin n, E i * Γ = Γ * E i := by
      intro i
      have hmul := mul_prod_mem E hanti i l hnd (hmem i)
      have hlen : 1 ≤ l.length := List.length_pos_of_mem (hmem i)
      have hev1 : Even (l.length - 1) := by
        obtain ⟨m, hm⟩ := hodd
        exact ⟨m, by omega⟩
      rw [hev1.neg_one_pow, one_smul] at hmul
      simp only [Γ, mul_smul_comm, smul_mul_assoc, hmul]
    let U : Submodule ℂ S := LinearMap.ker (Γ - 1)
    have hU : ∀ i x, x ∈ U → E i x ∈ U := by
      intro i x hx
      simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx ⊢
      have h1 : (E i * Γ) x = (Γ * E i) x := by rw [hcomm i]
      simp only [Module.End.mul_apply] at h1
      rw [← h1, hx]
    rcases hIrr U hU with hbot | htop
    · right
      have hΓneg : Γ = -1 := by
        ext x
        have hx : (Γ - 1) ((Γ + 1) x) = 0 := by
          have hmul : (Γ - 1) * (Γ + 1) = 0 := by
            calc (Γ - 1) * (Γ + 1) = Γ ^ 2 - 1 := by noncomm_ring
              _ = 0 := by rw [hΓ2, sub_self]
          exact LinearMap.ext_iff.mp hmul x
        have hmemker : (Γ + 1) x ∈ U := hx
        rw [hbot, Submodule.mem_bot] at hmemker
        simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.neg_apply] at hmemker ⊢
        exact eq_neg_of_add_eq_zero_left hmemker
      simp [t, hΓneg, LinearMap.trace_one, d]
    · left
      have hΓpos : Γ = 1 := by
        ext x
        have hx : x ∈ U := htop.symm ▸ Submodule.mem_top
        simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx
        exact hx
      simp [t, hΓpos, LinearMap.trace_one, d]
