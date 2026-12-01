import OMAStatements.S_mo_315990
import Mathlib

/- Work with the nonprincipal quadratic ideal I=(2,1+t), for t²=-9
(in the order Z[3i]) and t²=-5 respectively. The index of (2+(1+t)y)
in I is its norm divided by 2: 2+2y+cy², with c=5 and 3 respectively.
This computes the residual divisor of the section of I. For odd y the
index is odd, and every odd prime dividing y is avoided. Making y a
multiple of the listed primes is the explicit local-generator argument
for this lattice. We work throughout in coordinates. -/
private theorem badFactor (n : ℕ) (hn : n % 4 = 3) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  induction n using Nat.recOnMul with
  | zero => norm_num at hn
  | one => norm_num at hn
  | prime p hp => exact ⟨p, hp, dvd_rfl, hn⟩
  | mul a b ia ib =>
    rw [Nat.mul_mod] at hn
    have h : a % 4 = 3 ∨ b % 4 = 3 := by
      have h₁ := Nat.mod_lt a (by decide : 0 < 4)
      have h₂ := Nat.mod_lt b (by decide : 0 < 4)
      interval_cases a % 4 <;> interval_cases b % 4 <;> norm_num at *
    rcases h with h | h
    · obtain ⟨p,hp,hd,hm⟩ := ia h
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _,hm⟩
    · obtain ⟨p,hp,hd,hm⟩ := ib h
      exact ⟨p,hp,dvd_mul_of_dvd_right hd _,hm⟩

private lemma avoid {y c p : ℕ} (ho : Odd (2+2*y+c*y^2))
    (hp : p.Prime) (hd : p ∣ 2+2*y+c*y^2) : ¬ p ∣ y := by
  intro hy
  have h₁ := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) c)).mpr hd
  have h₂ := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hy 2)).mpr h₁
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
  subst p
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)

private lemma oddProd {r : ℕ} (hr : Odd r) (h : {p : ℕ | p.Prime ∧ p % 4 = r}.Finite) : Odd (∏ p ∈ h.toFinset, p) := by
  have aux (s : Finset ℕ) (hs : ∀ p ∈ s, Odd p) : Odd (∏ p ∈ s, p) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (hs a (Finset.mem_insert_self ..)).mul (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
  apply aux
  intro p hp
  have hm := (h.mem_toFinset.mp hp).2
  rw [Nat.odd_iff] at hr ⊢
  omega

theorem OMA.solution : type_of% @OMA.S_mo_315990.main := by
  classical
  constructor
  · intro h
    let y := 3 * ∏ p ∈ h.toFinset, p
    have hy : Odd y := Odd.mul (by decide : Odd (3:ℕ)) (oddProd (by decide) h)
    have ho : Odd (2+2*y+5*y^2) := by grind only [Nat.odd_iff, Nat.add_mod, Nat.mul_mod, pow_two]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (n := 2+2*y+5*y^2) (by omega)
    have ha := avoid ho hp hd
    have : Fact p.Prime := ⟨hp⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    have hn : (y : ZMod p) ≠ 0 := fun e => ha ((ZMod.natCast_eq_zero_iff _ _).mp e)
    have ht : (3 : ZMod p) ≠ 0 := by
      intro e
      apply ha
      exact dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using e)) _
    have hs : IsSquare (-1 : ZMod p) := by
      refine ⟨(2+y)/(3*y), ?_⟩
      field_simp
      linear_combination -2 * hz
    have hm := ZMod.exists_sq_eq_neg_one_iff.mp hs
    have hne : p ≠ 2 := by
      intro e; subst p
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
    have hpodd := (hp.eq_two_or_odd.resolve_left hne)
    have hr : p % 4 = 1 := by omega
    exact ha (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) (h.mem_toFinset.mpr ⟨hp,hr⟩)) 3)
  · intro h
    let y := ∏ p ∈ h.toFinset, p
    have hy : Odd y := oddProd (by decide) h
    have hr : (2+2*y+3*y^2) % 4 = 3 := by
      obtain ⟨k,hk⟩ := hy
      rw [hk]
      ring_nf
      omega
    obtain ⟨p,hp,hd,hm⟩ := badFactor _ hr
    have ho : Odd (2+2*y+3*y^2) := by rw [Nat.odd_iff]; omega
    exact avoid ho hp hd (Finset.dvd_prod_of_mem (fun p : ℕ => p) (h.mem_toFinset.mpr ⟨hp,hm⟩))
