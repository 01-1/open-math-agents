import OMAStatements.S_mo_339373
import Mathlib
open Finset OMA.S_mo_339373
private lemma divis {i q : ℕ} (hq : 0 < q) (hi : 2*q+8 < i) (hn : ¬ i.Prime) : i*q ∣ (i-1).factorial := by
 obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ i)).mp hn
 have h1 : 2 ≤ a := by by_contra! h; interval_cases a <;> simp_all
 have h2 : 2 ≤ b := by by_contra! h; interval_cases b <;> simp_all
 have hh : 2*(a+b) ≤ i+4 := by nlinarith [Nat.zero_le ((a-2)*(b-2)), Nat.sub_add_cancel h1, Nat.sub_add_cancel h2, Nat.mul_sub_left_distrib a b 2, Nat.mul_sub_right_distrib a 2 (b-2)]
 rw [← e]
 exact dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) le_rfl) (Nat.dvd_factorial (by omega) le_rfl)) (Nat.dvd_factorial hq le_rfl)) (dvd_trans (Nat.mul_dvd_mul (Nat.factorial_mul_factorial_dvd_factorial_add a b) (dvd_refl q.factorial)) (dvd_trans (Nat.factorial_mul_factorial_dvd_factorial_add (a+b) q) (Nat.factorial_dvd_factorial (by omega))))

theorem OMA.solution : type_of% @OMA.S_mo_339373.main := by
 intro n q p x hq
 let t := Icc 1 n
 let u := t.filter Nat.Prime
 let v := t.filter (· ≤ 2*q+8)
 have hv : v.card ≤ 2*q+8 := by
  have h : v ⊆ Icc 1 (2*q+8) := by intro i hi; simp [v,t] at hi; simp [hi]
  simpa using card_le_card h
 let f := fun i : ℕ => (((i-1).factorial : ℝ) / i)^2
 let d := x - p * Real.pi / q
 have H (i : ℕ) (hi : i ∈ t) : Real.sin (((i-1).factorial : ℝ)*x/i)^2 ≤ (if i ∈ u then (1:ℝ) else 0) + (if i ∈ v then 1 else 0) + d^2*f i := by
  have hp := Real.sin_sq_le_one (((i-1).factorial : ℝ)*x/i)
  have pos : 0 ≤ d^2*f i := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hu : i ∈ u <;> by_cases hw : i ∈ v <;> simp [hu,hw] <;> try linarith
  have ni : ¬ i.Prime := by simpa [u,hi] using hu
  have big : 2*q+8 < i := by simpa [v,hi] using hw
  obtain ⟨k,hk⟩ := divis hq big ni
  have he : ((i-1).factorial : ℝ) = i*q*k := by exact_mod_cast hk
  have ei : (i:ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have eq : (q:ℝ) ≠ 0 := by positivity
  let z := ((i-1).factorial : ℝ)/i*d
  have E : ((i-1).factorial : ℝ)*x/i = z + ((k:ℤ)*p : ℤ)*Real.pi := by push_cast; dsimp [z,d]; rw [he]; field_simp; ring
  have A : |Real.sin (((i-1).factorial : ℝ)*x/i)| ≤ |z| := by rw [E, Real.sin_add_int_mul_pi, abs_mul, abs_zpow]; simpa using Real.abs_sin_le_abs (x := z)
  have B := pow_le_pow_left₀ (abs_nonneg _) A 2
  rw [sq_abs,sq_abs] at B
  simpa [z,f,mul_pow,mul_comm] using B
 change (∑ i ∈ t, _) ≤ _
 have U : t ∩ u = u := by ext i; simp [u]
 have V : t ∩ v = v := by ext i; simp [v]
 calc
  _ ≤ _ := sum_le_sum H
  _ = (u.card:ℝ) + v.card + d^2 * ∑ i ∈ t, f i := by rw [sum_add_distrib,sum_add_distrib, mul_sum]; simp [U,V]
  _ ≤ _ := by gcongr
