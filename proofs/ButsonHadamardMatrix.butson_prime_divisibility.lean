import FormalConjectures.Wikipedia.ButsonHadamardMatrix

/-!
# Butson's prime divisibility theorem

Shorter version of the proof by @TheWaler (#209) and its earlier shortening: the same
argument, with the fibre counting done by `Finset.sum_fiberwise` and
`Finset.card_eq_sum_card_fiberwise`, and the equal multiplicities from
`IsPrimitiveRoot.sum_eq_zero_iff_forall_eq`.
-/

open Finset

theorem OMA.solution : type_of% @ButsonHadamardMatrix.butson_prime_divisibility := by
  intro p n hp hn ⟨M, _, hpow, horth⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let a j := M ⟨0, by omega⟩ j * star (M ⟨1, by omega⟩ j)
  have h0 : ∑ j, a j = 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, a] using
      congr_fun (congr_fun horth ⟨0, by omega⟩) ⟨1, by omega⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ p := ⟨_, Complex.isPrimitiveRoot_exp p hp.ne_zero⟩
  choose f hf hfa using fun j => hζ.eq_pow_of_pow_eq_one (show a j ^ p = 1 by
    rw [mul_pow, ← star_pow, hpow, hpow, star_one, one_mul])
  let g j : Fin p := ⟨f j, hf j⟩
  have hc := (hζ.sum_eq_zero_iff_forall_eq hp fun i => (#{j | g j = i} : ℚ)).1 (by
    rw [← h0, ← sum_fiberwise univ g]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun j hj => (by rw [← hfa j, ← (mem_filter.1 hj).2] : a j = ζ ^ (i : ℕ))]
    simp)
  exact Dvd.intro _ (by simpa [sum_congr rfl fun i _ =>
    (by exact_mod_cast hc i 0 : #{j | g j = i} = #{j | g j = 0})] using
    (card_eq_sum_card_fiberwise (f := g) (s := univ) (t := univ) (by simp)).symm)
