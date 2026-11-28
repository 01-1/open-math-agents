import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2

-- Credit: @astrobiopunk
-- Split off the unconditional small-prime estimate of Ford and Konyagin,
-- Divisibility of the central binomial coefficient, Proposition 1 with ℓ = 1.
-- Use x = N+9 and δ = 1/k, and sum the exceptional count over 18 shifts.
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2

/-- Joint density for the primes above the moving cutoff, with each binomial
coefficient evaluated at the individual integer whose factorization is tested. -/
def H1 : Prop := by
  classical
  exact ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((Finset.range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Finset.Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        N < p ^ k → t.factorization p ≤ t.centralBinom.factorization p)).card

/-- The absolute density lost to small prime powers can be made arbitrarily small.
Proposition 1 applies at each t without conditioning on the large-prime tests. -/
def H2 : Prop := by
  classical
  exact ∀ D : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∃ L : ℕ, ∀ N ≥ L,
    D * ((Finset.range N).filter (fun m => 9 ≤ m ∧
      ∃ t ∈ Finset.Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ 17 < p ∧
        p ^ k ≤ N ∧ t.centralBinom.factorization p < t.factorization p)).card ≤ N

/-- In a nine-term block, at most one term t is divisible by p > 17.
From t to the endpoint, none of the next eight denominator factors or the next
sixteen numerator factors in the central-binomial factorial ratio is divisible by p. -/
def H3 : Prop := ∀ n : ℕ, 9 ≤ n → ∀ p : ℕ, p.Prime → 17 < p →
  (∀ t ∈ Finset.Icc (n - 8) n, t.factorization p ≤ t.centralBinom.factorization p) →
  (n.descFactorial 9).factorization p ≤ n.centralBinom.factorization p

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2.H2 := by
  classical
  rintro ⟨C, hC⟩ hsmall hblock
  refine ⟨2 * C, fun M => ?_⟩
  obtain ⟨k, hk, L, hL⟩ := hsmall (2 * C)
  obtain ⟨N, hN, hlarge⟩ := hC k hk (max M L)
  refine ⟨N, (le_max_left M L).trans hN, ?_⟩
  have hbad := hL N ((le_max_right M L).trans hN)
  let G := (Finset.range N).filter (fun m => 9 ≤ m ∧
    ∀ t ∈ Finset.Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
      N < p ^ k → t.factorization p ≤ t.centralBinom.factorization p)
  let B := (Finset.range N).filter (fun m => 9 ≤ m ∧
    ∃ t ∈ Finset.Icc (m - 8) (m + 9), ∃ p : ℕ, p.Prime ∧ 17 < p ∧
      p ^ k ≤ N ∧ t.centralBinom.factorization p < t.factorization p)
  let F := (Finset.range N).filter (fun m => 9 ≤ m ∧
    ∀ p : ℕ, p.Prime → 17 < p →
      (m.descFactorial 9).factorization p ≤ m.centralBinom.factorization p ∧
      ((m + 9).descFactorial 9).factorization p ≤ (m + 9).centralBinom.factorization p)
  change N < C * G.card at hlarge
  change (2 * C) * B.card ≤ N at hbad
  change N < (2 * C) * F.card
  have hsub : G ⊆ F ∪ B := by
    intro m hm
    obtain ⟨hr, hm9, htests⟩ := Finset.mem_filter.mp hm
    by_cases hb : m ∈ B
    · exact Finset.mem_union_right _ hb
    apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨hr, hm9, fun p hp h17 => ?_⟩
    have pass (t : ℕ) (ht : t ∈ Finset.Icc (m - 8) (m + 9)) :
        t.factorization p ≤ t.centralBinom.factorization p := by
      by_cases hcut : N < p ^ k
      · exact htests t ht p hp h17 hcut
      by_contra! hfail
      exact hb (Finset.mem_filter.mpr ⟨hr, hm9, t, ht, p, hp, h17, by omega, hfail⟩)
    constructor
    · apply hblock m hm9 p hp h17
      intro t ht
      exact pass t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
        (Finset.mem_Icc.mp ht).2.trans (by omega)⟩)
    · apply hblock (m + 9) (by omega) p hp h17
      intro t ht
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ht
      exact pass t (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le F B)
  have hmul := Nat.mul_le_mul_left C hcard
  rw [Nat.mul_add] at hmul
  rw [Nat.mul_assoc] at hbad ⊢
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2
