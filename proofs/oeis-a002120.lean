import OMAStatements.S_oeis_a002120

namespace OMA.Proof_oeis_a002120

open OMA.S_oeis_a002120

private noncomputable def f : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => -2
  | n + 3 =>
    (if Nat.Prime (n + 3) then (-1 : ℤ) ^ (n + 3 + 1) * (n + 3 : ℤ) else 0) - f (n + 1) +
      ∑ q ∈ (Finset.range (n + 3)).attach,
        if hq : q.1.Prime ∧ 3 ≤ q.1 then f (n + 3 - q.1) else 0
termination_by n => n
decreasing_by
  · omega
  · have := hq.2; omega

private lemma f_spec : IsA002120 f := by
  refine ⟨by simp [f], by simp [f], by simp [f], ?_⟩
  intro n hn
  rcases n with _ | _ | _ | n
  · omega
  · omega
  · omega
  · have hsum :
        (∑ q ∈ (Finset.range (n + 3)).attach,
          if hq : q.1.Prime ∧ 3 ≤ q.1 then f (n + 3 - q.1) else 0) =
        ∑ q ∈ (Finset.range (n + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
          f (n + 3 - q) := by
      have h1 : (∑ q ∈ (Finset.range (n + 3)).attach,
          if hq : q.1.Prime ∧ 3 ≤ q.1 then f (n + 3 - q.1) else 0) =
          ∑ q ∈ Finset.range (n + 3),
            if Nat.Prime q ∧ 3 ≤ q then f (n + 3 - q) else 0 := by
        simpa using Finset.sum_attach (Finset.range (n + 3))
          (fun q => if Nat.Prime q ∧ 3 ≤ q then f (n + 3 - q) else 0)
      rw [h1, ← Finset.sum_filter]
    have hf : f (n + 3) =
        (if Nat.Prime (n + 3) then (-1 : ℤ) ^ (n + 3 + 1) * (n + 3 : ℤ) else 0) - f (n + 1) +
          ∑ q ∈ (Finset.range (n + 3)).attach,
            if hq : q.1.Prime ∧ 3 ≤ q.1 then f (n + 3 - q.1) else 0 := by
      rw [f]
    rw [hf, hsum]
    simp only [show n + 3 - 2 = n + 1 by omega]
    split_ifs <;> push_cast <;> ring

private lemma unique_of_isA002120 {a b : ℕ → ℤ} (ha : IsA002120 a) (hb : IsA002120 b) :
    a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n
    · rw [ha.1, hb.1]
    · rw [ha.2.1, hb.2.1]
    · rw [ha.2.2.1, hb.2.2.1]
    · have ha_eq := ha.2.2.2 (n + 3) (by omega)
      have hb_eq := hb.2.2.2 (n + 3) (by omega)
      have hsub2 : a (n + 3 - 2) = b (n + 3 - 2) := ih (n + 3 - 2) (by omega)
      have hsum : (∑ q ∈ (Finset.range (n + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
            a (n + 3 - q)) =
          ∑ q ∈ (Finset.range (n + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
            b (n + 3 - q) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.2
        exact ih (n + 3 - q) (by omega)
      linarith

end OMA.Proof_oeis_a002120

open OMA.S_oeis_a002120 OMA.Proof_oeis_a002120 in
theorem OMA.solution : type_of% @OMA.S_oeis_a002120.main :=
  ⟨f, f_spec, fun _ hy => unique_of_isA002120 hy f_spec⟩
