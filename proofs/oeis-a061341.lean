import OMAStatements.S_oeis_a061341

/-!
# The last digits occurring in A061341

Credit: Robert Leshner (@rleshner).

The key decimal factorization is 9·3138³ = 27|8|1|0|0|216|64|8.
Write 3138 = t b and set a = 3 t³ b. In the expansion of (a·10^m+b)³ the
middle coefficients are (3 t² b)³ and 9·3138³. Choosing m large enough
separates all four coefficients with zero cube blocks as needed. The choices
(t,b,m) = (2,1569,13) and (6,523,15) give counterexamples to the two claims.
For a root ending in 7 use t b = 50005, t = 365, b = 137, m = 24;
here 9·50005³ = 1|125|3375|3375|1|125. A root ending in 8 arises from
t b = 3138 with t = 1. Together with small terms from the published table
these examples exhaust the possible nonzero final digits.
-/
namespace OMA.S_oeis_a061341

/-- Both concatenations are checked digit by digit against the cubes. -/
theorem witnesses : member 376560000000001569 ∧ member 338904000000000000523 := by
  constructor
  · exact ⟨by decide, [37656,18828,0,3,2,1,0,0,6,4,2,0,0,0,1569],
      by decide, by decide +kernel⟩
  · exact ⟨by decide, [338904,56484,0,0,0,3,2,1,0,0,6,4,2,0,0,0,0,0,0,523],
      by decide, by decide +kernel⟩

/-- A number of the proposed special form ends in 03, whereas this one ends in 23. -/
theorem exceptional_three : ¬ ∃ k : ℕ, 2 ≤ k ∧ 338904000000000000523 = 3*10^k+3 := by
  rintro ⟨k, hk, h⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have := congrArg (fun v : ℕ => v % 100) h
  norm_num [pow_add, Nat.add_mod, Nat.mul_mod] at this

/-- The possible final digits are exactly the nine nonzero decimal digits. -/
theorem final_digits (d : ℕ) :
    (∃ n : ℕ, member n ∧ n % 10 = d) ↔ 1 ≤ d ∧ d ≤ 9 := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hn' := hn.1
    omega
  · rintro ⟨h₁,h₂⟩
    interval_cases d
    · refine ⟨6001, ⟨by decide,
        [6,1,0,2,0,1,2,0,0,1], by decide, ?_⟩, by decide⟩
      decide +kernel
    · refine ⟨22, ⟨by decide,
        [1,0,4,2], by decide, ?_⟩, by decide⟩
      decide +kernel
    · exact ⟨338904000000000000523, witnesses.2, by decide⟩
    · refine ⟨50024, ⟨by decide,
        [5,1,2,0,0,2,4,24], by decide, ?_⟩, by decide⟩
      decide +kernel
    · refine ⟨50015, ⟨by decide,
        [5,1,5,15,15], by decide, ?_⟩, by decide⟩
      decide +kernel
    · refine ⟨1006, ⟨by decide,
        [1,0,1,2,1,0,2,6], by decide, ?_⟩, by decide⟩
      decide +kernel
    · refine ⟨19985748375000000000000000000000137, ⟨by decide,
        [19985748375,54755475] ++ List.replicate 8 0 ++ [1,5,15,15,1,5] ++ List.replicate 17 0 ++ [137], by decide, ?_⟩, by decide⟩
      decide +kernel
    · refine ⟨9414000000003138, ⟨by decide,
        [9414,9414,3,2,1,0,0,6,4,2,0,3138], by decide, ?_⟩, by decide⟩
      decide +kernel
    · exact ⟨376560000000001569, witnesses.1, by decide⟩

end OMA.S_oeis_a061341

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a061341.main) := by
  intro h
  have h₉ := (h _ OMA.S_oeis_a061341.witnesses.1).1
  exact (by decide : 376560000000001569 % 10 ∉ ({1,2,3,4,5,6,8} : Finset ℕ)) h₉
