import FormalConjectures.OEIS.«107247»

open OeisA107247

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma large_factor_prime : Nat.Prime 5045088967 := by norm_num

/-- Each witness records the two prime factors of the nonacci sum of squares. -/
theorem OMA.solution : type_of% @OeisA107247.known_prime_and_semiprimes := by
  have product (n p q : ℕ) (value : a n = p * q) (hp : p.Prime) (hq : q.Prime) :
      (a n).IsSemiprime := value ▸ hp.mul_isAlmostPrime_two hq
  refine ⟨?_,
    product 9 2 3 ?_ ?_ ?_,
    product 10 2 11 ?_ ?_ ?_,
    product 11 2 43 ?_ ?_ ?_,
    product 13 2 683 ?_ ?_ ?_,
    product 14 2 2731 ?_ ?_ ?_,
    product 16 2 43691 ?_ ?_ ?_,
    product 17 37 9419 ?_ ?_ ?_,
    product 27 71 5045088967 ?_ ?_ large_factor_prime⟩
  all_goals first | (norm_num; done) | decide +kernel
