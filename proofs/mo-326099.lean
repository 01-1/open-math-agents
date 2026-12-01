import OMAStatements.S_mo_326099
import Mathlib
open OMA.S_mo_326099 Finset
private lemma orth (q h : ℕ) (hq : 0 < q) (hh : h < q) :
    (∑ d ∈ range (q*q), root q ^ ((d+1)*(h+1))) = if h=q-1 then ((q*q : ℕ) : ℂ) else 0 := by
  have P : IsPrimitiveRoot (root q) q := Complex.isPrimitiveRoot_exp q hq.ne'
  let x := root q ^ (h+1)
  have eqp (d : ℕ) : root q ^ ((d+1)*(h+1)) = x^d*x := by rw [← pow_succ]; dsimp [x]; rw [← pow_mul, Nat.mul_comm]
  simp_rw [eqp]
  rw [← sum_mul]
  split_ifs with e
  · have he : h+1=q := by omega
    have hx : x = 1 := by simpa [x, he] using P.pow_eq_one
    simp [hx]
  · have hn : x ≠ 1 := by
      intro he
      have hd := P.dvd_of_pow_eq_one (h+1) he
      have := Nat.le_of_dvd (Nat.succ_pos h) hd
      omega
    have hx : x^(q*q) = 1 := by
      dsimp [x]; rw [← pow_mul, show (h+1)*(q*q) = q*((h+1)*q) by ring, pow_mul, P.pow_eq_one, one_pow]
    have hg := geom_sum_mul x (q*q)
    rw [hx, sub_self] at hg
    rw [(mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hn), zero_mul]

private lemma value (q : ℕ) (hq : 0 < q) : total q (q*q) = (q : ℂ) * ((q*q : ℕ) : ℂ)^2 := by
  unfold total
  simp_rw [pow_add, ←mul_assoc, ←mul_sum, ←sum_mul, ←mul_sum]
  have hm : q-1 ∈ range q := mem_range.mpr (by omega)
  calc
    _ = ∑ h ∈ range q, ∑ k ∈ range q, ((Nat.gcd ((h+1)+(k+1)) q : ℂ) * (if h=q-1 then ((q*q : ℕ) : ℂ) else 0)) * (if k=q-1 then ((q*q : ℕ) : ℂ) else 0) := by
      apply sum_congr rfl; intro h hh; apply sum_congr rfl; intro k hk
      rw [orth q h hq (mem_range.mp hh), orth q k hq (mem_range.mp hk)]
    _ = _ := by simp [ite_mul, mul_ite, hm, Nat.sub_add_cancel hq, pow_two, mul_assoc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326099.main) := by
  intro hall
  obtain ⟨C,hC,H⟩ := hall 1 (by norm_num)
  obtain ⟨q,hq⟩ := exists_nat_gt (2*C+1)
  have hpos : 0 < q := by
    have : (0:ℝ) < (q:ℝ) := by linarith
    exact_mod_cast this
  have h := H q (q*q) hpos (Nat.mul_pos hpos hpos)
  rw [value q hpos, norm_mul, norm_pow, norm_natCast, norm_natCast] at h
  norm_num [Nat.cast_mul] at h
  have h1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq4 : (0:ℝ) < (q:ℝ)^4 := by positivity
  have h34 : (q:ℝ)^3 ≤ (q:ℝ)^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0:ℝ) ≤ (q:ℝ)^3 by positivity)]
  nlinarith [mul_nonneg hC.le (sub_nonneg.mpr h34), mul_pos (show (0:ℝ) < q-2*C by linarith) hq4]
