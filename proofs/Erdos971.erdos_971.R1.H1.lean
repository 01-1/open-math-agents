import OMAReductions.R_Erdos971_erdos_971_R1

namespace Erdos971Bridge

open Filter Finset Real

lemma least_mem {a d : ℕ} (hd : d ≠ 0) (ha : a.Coprime d) :
    (Erdos971.leastCongruentPrime a d).Prime ∧
      Erdos971.leastCongruentPrime a d ≡ a [MOD d] := by
  obtain ⟨p, -, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hd ha
  have hne : ({p : ℕ | p.Prime ∧ p ≡ a [MOD d]} : Set ℕ).Nonempty := ⟨p, hp, hpa⟩
  exact Nat.sInf_mem hne

end Erdos971Bridge

open Filter Finset Real in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos971_erdos_971_R1.H1 := by
  rintro ⟨m, M, hm, hM, hev⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨1 / (m : ℝ), by positivity, 1 / (M : ℝ), by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with d hd hd1
  have hd0 : d ≠ 0 := by omega
  have hsub : ((Finset.range d).filter (fun a =>
      a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
        (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ) < (p : ℝ))) ⊆
      ((Finset.range d).filter (fun a =>
        a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
          (1 + 1 / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ))) := by
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    obtain ⟨har, hac, hall⟩ := ha
    obtain ⟨hp, hpa⟩ := Erdos971Bridge.least_mem hd0 hac
    exact ⟨har, hac, hall _ hp hpa⟩
  have hcard := Finset.card_le_card hsub
  have h1 : (d.totient : ℝ) ≤ (M : ℝ) * (((Finset.range d).filter (fun a =>
      a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
        (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ) < (p : ℝ))).card : ℝ) := by
    exact_mod_cast hd
  have h2 : (((Finset.range d).filter (fun a =>
      a.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ a [MOD d] →
        (1 + (1 : ℝ) / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ) < (p : ℝ))).card : ℝ) ≤
      (((Finset.range d).filter (fun a =>
        a.Coprime d ∧ (Erdos971.leastCongruentPrime a d : ℝ) >
          (1 + 1 / (m : ℝ)) * (d.totient : ℝ) * Real.log (d : ℝ))).card : ℝ) := by
    exact_mod_cast hcard
  rw [one_div_mul_eq_div, div_le_iff₀ hM']
  nlinarith
