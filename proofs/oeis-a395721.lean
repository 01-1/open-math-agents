import OMAStatements.S_oeis_a395721
import Mathlib

open UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a395721.main := by
  intro n _ hodd
  have key : ∀ k : ℕ, k ≠ 0 → 2 ∣ k →
      ¬ radical k ∣ OMA.S_oeis_a395721.squarefreeTerm n := by
    intro k hk h2 hdvd
    have h : 2 ∣ radical k :=
      (dvd_radical_iff_of_irreducible Nat.prime_two.prime.irreducible hk).mpr h2
    have h2m : 2 ∣ OMA.S_oeis_a395721.squarefreeTerm n := dvd_trans h hdvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2m)
  have hempty : ¬ (OMA.S_oeis_a395721.candidates
      (OMA.S_oeis_a395721.squarefreeTerm n)).Nonempty := by
    rintro ⟨k, hk⟩
    unfold OMA.S_oeis_a395721.candidates at hk
    rw [Finset.mem_filter] at hk
    obtain ⟨_, hpos, h1, h2⟩ := hk
    rcases Nat.even_or_odd k with he | ho
    · exact key k (by omega) (even_iff_two_dvd.mp he) h1
    · exact key (k + 1) (by omega) (even_iff_two_dvd.mp ho.add_one) h2
  unfold OMA.S_oeis_a395721.a
  simp only [dif_neg hempty]
