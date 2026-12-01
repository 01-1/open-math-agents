import OMAStatements.S_mo_70812

namespace OMA.X_mo_70812

/-- Turn a triple iterated sum into a sum over `ℕ × ℕ × ℕ`. -/
theorem triple (F : ℕ → ℕ → ℕ → ENNReal) :
    (∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ, F a b c) = ∑' p : ℕ × ℕ × ℕ, F p.1 p.2.1 p.2.2 := by
  calc (∑' a : ℕ, ∑' b : ℕ, ∑' c : ℕ, F a b c) = ∑' a : ℕ, ∑' q : ℕ × ℕ, F a q.1 q.2 :=
        tsum_congr fun a => (ENNReal.tsum_prod (f := fun b c => F a b c)).symm
    _ = ∑' p : ℕ × ℕ × ℕ, F p.1 p.2.1 p.2.2 :=
        (ENNReal.tsum_prod (f := fun (a : ℕ) (q : ℕ × ℕ) => F a q.1 q.2)).symm

def S : Set (ℕ × ℕ × ℕ) := {p | 2 * p.2.2 ≤ p.1 + p.2.1}
def T : Set (ℕ × ℕ × ℕ) := {q | q.2.2 ≤ 2 * q.2.1 + q.1}

def e : S ≃ T where
  toFun p := ⟨(p.1.1 + p.1.2.1 - 2 * p.1.2.2, p.1.2.2, p.1.1), by
    have := p.2; simp only [S, T, Set.mem_ofPred_eq] at this ⊢; omega⟩
  invFun q := ⟨(q.1.2.2, 2 * q.1.2.1 + q.1.1 - q.1.2.2, q.1.2.1), by
    have := q.2; simp only [S, T, Set.mem_ofPred_eq] at this ⊢; omega⟩
  left_inv p := by
    obtain ⟨⟨n, m, μ⟩, h⟩ := p
    simp only [S, Set.mem_ofPred_eq] at h
    ext <;> simp <;> omega
  right_inv q := by
    obtain ⟨⟨l, μ, n⟩, h⟩ := q
    simp only [T, Set.mem_ofPred_eq] at h
    ext <;> simp <;> omega

end OMA.X_mo_70812

open OMA.X_mo_70812 in
theorem OMA.solution : type_of% @OMA.S_mo_70812.main := by
  intro f
  classical
  have hL : ∀ n m : ℕ, (∑ μ ∈ Finset.range ((m + n) / 2 + 1), f n m μ (n + m - 2 * μ)) =
      ∑' μ : ℕ, S.indicator (fun p => f p.1 p.2.1 p.2.2 (p.1 + p.2.1 - 2 * p.2.2)) (n, m, μ) := by
    intro n m
    rw [tsum_eq_sum (s := Finset.range ((m + n) / 2 + 1))]
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [Set.indicator_of_mem]
      simp only [Finset.mem_range] at hμ
      simp only [S, Set.mem_ofPred_eq]; omega
    · intro μ hμ
      rw [Set.indicator_of_notMem]
      simp only [Finset.mem_range] at hμ
      simp only [S, Set.mem_ofPred_eq]; omega
  have hR : ∀ l μ : ℕ, (∑ n ∈ Finset.range (2 * μ + l + 1), f n (2 * μ + l - n) μ l) =
      ∑' n : ℕ, T.indicator (fun q => f q.2.2 (2 * q.2.1 + q.1 - q.2.2) q.2.1 q.1) (l, μ, n) := by
    intro l μ
    rw [tsum_eq_sum (s := Finset.range (2 * μ + l + 1))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Set.indicator_of_mem]
      simp only [Finset.mem_range] at hn
      simp only [T, Set.mem_ofPred_eq]; omega
    · intro n hn
      rw [Set.indicator_of_notMem]
      simp only [Finset.mem_range] at hn
      simp only [T, Set.mem_ofPred_eq]; omega
  simp_rw [hL, hR]
  rw [triple (fun n m μ => S.indicator (fun p => f p.1 p.2.1 p.2.2 (p.1 + p.2.1 - 2 * p.2.2))
      (n, m, μ)),
    triple (fun l μ n => T.indicator (fun q => f q.2.2 (2 * q.2.1 + q.1 - q.2.2) q.2.1 q.1)
      (l, μ, n))]
  rw [← tsum_subtype, ← tsum_subtype, ← Equiv.tsum_eq e]
  refine tsum_congr fun p => ?_
  obtain ⟨⟨n, m, μ⟩, h⟩ := p
  simp only [S, Set.mem_ofPred_eq] at h
  simp only [e, Equiv.coe_fn_mk]
  congr 1
  omega
