import OMAReductions.R_oeis_a106303_R1
import Mathlib

open Matrix Function OMA.S_oeis_a106303
open scoped Matrix

private def shiftMatrix (R : Type*) [Semiring R] : Matrix (Fin 5) (Fin 5) R :=
  !![0,1,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,1; 1,1,1,1,1]

private def state (m k : ℕ) (i : Fin 5) : ZMod m := f (k+i.val)

private theorem shift_state (m k : ℕ) : shiftMatrix (ZMod m) *ᵥ state m k = state m (k+1) := by
  funext i
  fin_cases i <;> simp [shiftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, state, f,
    Nat.add_assoc, Nat.cast_add]

private theorem orbit_state (m k : ℕ) :
    (fun v => shiftMatrix (ZMod m) *ᵥ v)^[k] (state m 0) = state m k := by
  induction k with
  | zero => rfl
  | succ k hk =>
    rw [Function.iterate_succ_apply', hk, shift_state]

private theorem orbit_matrix {R : Type*} [Semiring R] (k : ℕ) (v : Fin 5 → R) :
    (fun x => shiftMatrix R *ᵥ x)^[k] v = (shiftMatrix R)^k *ᵥ v := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [Function.iterate_succ_apply', hk, Matrix.mulVec_mulVec, pow_succ']

private theorem period_iff (m k : ℕ) :
    (∀ i, f (i+k) ≡ f i [MOD m]) ↔
    IsPeriodicPt (fun v => shiftMatrix (ZMod m) *ᵥ v) k (state m 0) := by
  rw [IsPeriodicPt, IsFixedPt, orbit_state]
  constructor
  · intro h
    funext i
    simpa [state, Nat.add_comm] using (ZMod.natCast_eq_natCast_iff _ _ m).2 (h i.val)
  · intro h i
    apply (ZMod.natCast_eq_natCast_iff _ _ m).1
    have H := congrArg ((fun v => shiftMatrix (ZMod m) *ᵥ v)^[i]) h
    rw [← orbit_state m k, ← Function.iterate_add_apply, orbit_state, orbit_state] at H
    simpa [state] using congrFun H (0 : Fin 5)

private theorem a_eq_period (m : ℕ) :
    a m = minimalPeriod (fun v => shiftMatrix (ZMod m) *ᵥ v) (state m 0) := by
  rw [a, minimalPeriod_eq_sInf_n_pos_IsPeriodicPt]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, period_iff]

private theorem binomial_lift {R : Type*} [Ring R] (D : R) (q : ℕ) :
    ∃ E : R, (1 + (5*q) • D)^5 = 1 + (25*q) • (D + (5:ℕ) • E) := by
  refine ⟨(2*q) • D^2 + (10*q^2) • D^3 + (25*q^3) • D^4 + (25*q^4) • D^5, ?_⟩
  have hex (U : R) : (1 + U)^5 =
      1 + (5:ℕ) • U + (10:ℕ) • U^2 + (10:ℕ) • U^3 + (5:ℕ) • U^4 + U^5 := by
    simp only [nsmul_eq_mul]
    push_cast
    noncomm_ring
  rw [hex]
  simp only [smul_pow, smul_add, smul_smul]
  have h₁ : (5:ℕ)*(5*q)=25*q := by ring
  have h₂ : (10:ℕ)*(5*q)^2=(25*q)*(5*(2*q)) := by ring
  have h₃ : (10:ℕ)*(5*q)^3=(25*q)*(5*(10*q^2)) := by ring
  have h₄ : (5:ℕ)*(5*q)^4=(25*q)*(5*(25*q^3)) := by ring
  have h₅ : (5*q)^5=(25*q)*(5*(25*q^4)) := by ring
  rw [h₁,h₂,h₃,h₄,h₅]
  abel

private def M25_2 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,1; 1,1,1,1,1; 1,2,2,2,2]

private theorem power25_2 : (shiftMatrix (ZMod 25))^2 = M25_2 := by
  calc
    _ = (shiftMatrix _)^(1+1) := rfl
    _ = _ := by
      rw [pow_add, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_3 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![0,0,0,1,0; 0,0,0,0,1; 1,1,1,1,1; 1,2,2,2,2; 2,3,4,4,4]

private theorem power25_3 : (shiftMatrix (ZMod 25))^3 = M25_3 := by
  calc
    _ = (shiftMatrix _)^(2+1) := rfl
    _ = _ := by
      rw [pow_add, power25_2, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_6 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![1,2,2,2,2; 2,3,4,4,4; 4,6,7,8,8; 8,12,14,15,16; 16,24,3,5,6]

private theorem power25_6 : (shiftMatrix (ZMod 25))^6 = M25_6 := by
  calc
    _ = (shiftMatrix _)^(3+3) := rfl
    _ = _ := by
      rw [pow_add, power25_3]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_12 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![11,17,8,16,20; 20,6,12,3,11; 11,6,17,23,14; 14,0,20,6,12; 12,1,12,7,18]

private theorem power25_12 : (shiftMatrix (ZMod 25))^12 = M25_12 := by
  calc
    _ = (shiftMatrix _)^(6+6) := rfl
    _ = _ := by
      rw [pow_add, power25_6]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_24 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![13,7,13,22,21; 21,9,3,9,18; 18,14,2,21,2; 2,20,16,4,23; 23,0,18,14,2]

private theorem power25_24 : (shiftMatrix (ZMod 25))^24 = M25_24 := by
  calc
    _ = (shiftMatrix _)^(12+12) := rfl
    _ = _ := by
      rw [pow_add, power25_12]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_48 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![2,1,21,4,23; 23,0,24,19,2; 2,0,2,1,21; 21,23,21,23,22; 22,18,20,18,20]

private theorem power25_48 : (shiftMatrix (ZMod 25))^48 = M25_48 := by
  calc
    _ = (shiftMatrix _)^(24+24) := rfl
    _ = _ := by
      rw [pow_add, power25_24]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_96 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![9,8,2,4,12; 12,21,20,14,16; 16,3,12,11,5; 5,21,8,17,16; 16,21,12,24,8]

private theorem power25_96 : (shiftMatrix (ZMod 25))^96 = M25_96 := by
  calc
    _ = (shiftMatrix _)^(48+48) := rfl
    _ = _ := by
      rw [pow_add, power25_48]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_97 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![12,21,20,14,16; 16,3,12,11,5; 5,21,8,17,16; 16,21,12,24,8; 8,24,4,20,7]

private theorem power25_97 : (shiftMatrix (ZMod 25))^97 = M25_97 := by
  calc
    _ = (shiftMatrix _)^(96+1) := rfl
    _ = _ := by
      rw [pow_add, power25_96, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_194 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![7,13,9,20,16; 16,23,4,0,11; 11,2,9,15,11; 11,22,13,20,1; 1,12,23,14,21]

private theorem power25_194 : (shiftMatrix (ZMod 25))^194 = M25_194 := by
  calc
    _ = (shiftMatrix _)^(97+97) := rfl
    _ = _ := by
      rw [pow_add, power25_97]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_195 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![16,23,4,0,11; 11,2,9,15,11; 11,22,13,20,1; 1,12,23,14,21; 21,22,8,19,10]

private theorem power25_195 : (shiftMatrix (ZMod 25))^195 = M25_195 := by
  calc
    _ = (shiftMatrix _)^(194+1) := rfl
    _ = _ := by
      rw [pow_add, power25_194, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_390 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![9,19,11,9,18; 18,2,12,4,2; 2,20,4,14,6; 6,8,1,10,20; 20,1,3,21,5]

private theorem power25_390 : (shiftMatrix (ZMod 25))^390 = M25_390 := by
  calc
    _ = (shiftMatrix _)^(195+195) := rfl
    _ = _ := by
      rw [pow_add, power25_195]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_780 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![9,19,9,4,11; 11,20,5,20,15; 15,1,10,20,10; 10,0,11,20,5; 5,15,5,16,0]

private theorem power25_780 : (shiftMatrix (ZMod 25))^780 = M25_780 := by
  calc
    _ = (shiftMatrix _)^(390+390) := rfl
    _ = _ := by
      rw [pow_add, power25_390]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M25_781 : Matrix (Fin 5) (Fin 5) (ZMod 25) := !![11,20,5,20,15; 15,1,10,20,10; 10,0,11,20,5; 5,15,5,16,0; 0,5,15,5,16]

private theorem power25_781 : (shiftMatrix (ZMod 25))^781 = M25_781 := by
  calc
    _ = (shiftMatrix _)^(780+1) := rfl
    _ = _ := by
      rw [pow_add, power25_780, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_2 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,1; 1,1,1,1,1; 1,2,2,2,2]

private theorem power5_2 : (shiftMatrix (ZMod 5))^2 = M5_2 := by
  calc
    _ = (shiftMatrix _)^(1+1) := rfl
    _ = _ := by
      rw [pow_add, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_4 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![0,0,0,0,1; 1,1,1,1,1; 1,2,2,2,2; 2,3,4,4,4; 4,1,2,3,3]

private theorem power5_4 : (shiftMatrix (ZMod 5))^4 = M5_4 := by
  calc
    _ = (shiftMatrix _)^(2+2) := rfl
    _ = _ := by
      rw [pow_add, power5_2]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_5 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![1,1,1,1,1; 1,2,2,2,2; 2,3,4,4,4; 4,1,2,3,3; 3,2,4,0,1]

private theorem power5_5 : (shiftMatrix (ZMod 5))^5 = M5_5 := by
  calc
    _ = (shiftMatrix _)^(4+1) := rfl
    _ = _ := by
      rw [pow_add, power5_4, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_10 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![1,4,3,0,1; 1,2,0,4,1; 1,2,3,1,0; 0,1,2,3,1; 1,1,2,3,4]

private theorem power5_10 : (shiftMatrix (ZMod 5))^10 = M5_10 := by
  calc
    _ = (shiftMatrix _)^(5+5) := rfl
    _ = _ := by
      rw [pow_add, power5_5]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_11 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![1,2,0,4,1; 1,2,3,1,0; 0,1,2,3,1; 1,1,2,3,4; 4,0,0,1,2]

private theorem power5_11 : (shiftMatrix (ZMod 5))^11 = M5_11 := by
  calc
    _ = (shiftMatrix _)^(10+1) := rfl
    _ = _ := by
      rw [pow_add, power5_10, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_8 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![4,1,2,3,3; 3,2,4,0,1; 1,4,3,0,1; 1,2,0,4,1; 1,2,3,1,0]

private theorem power5_8 : (shiftMatrix (ZMod 5))^8 = M5_8 := by
  calc
    _ = (shiftMatrix _)^(4+4) := rfl
    _ = _ := by
      rw [pow_add, power5_4]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_16 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![2,1,2,2,3; 3,0,4,0,0; 0,3,0,4,0; 0,0,3,0,4; 4,4,4,2,4]

private theorem power5_16 : (shiftMatrix (ZMod 5))^16 = M5_16 := by
  calc
    _ = (shiftMatrix _)^(8+8) := rfl
    _ = _ := by
      rw [pow_add, power5_8]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_17 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![3,0,4,0,0; 0,3,0,4,0; 0,0,3,0,4; 4,4,4,2,4; 4,3,3,3,1]

private theorem power5_17 : (shiftMatrix (ZMod 5))^17 = M5_17 := by
  calc
    _ = (shiftMatrix _)^(16+1) := rfl
    _ = _ := by
      rw [pow_add, power5_16, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_34 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![4,0,4,0,1; 1,0,1,0,1; 1,2,1,2,1; 1,2,3,2,3; 3,4,0,1,0]

private theorem power5_34 : (shiftMatrix (ZMod 5))^34 = M5_34 := by
  calc
    _ = (shiftMatrix _)^(17+17) := rfl
    _ = _ := by
      rw [pow_add, power5_17]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_35 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![1,0,1,0,1; 1,2,1,2,1; 1,2,3,2,3; 3,4,0,1,0; 0,3,4,0,1]

private theorem power5_35 : (shiftMatrix (ZMod 5))^35 = M5_35 := by
  calc
    _ = (shiftMatrix _)^(34+1) := rfl
    _ = _ := by
      rw [pow_add, power5_34, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_70 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![2,0,3,2,0; 0,2,0,3,2; 2,2,4,2,0; 0,2,2,4,2; 2,2,4,4,1]

private theorem power5_70 : (shiftMatrix (ZMod 5))^70 = M5_70 := by
  calc
    _ = (shiftMatrix _)^(35+35) := rfl
    _ = _ := by
      rw [pow_add, power5_35]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def M5_71 : Matrix (Fin 5) (Fin 5) (ZMod 5) := !![0,2,0,3,2; 2,2,4,2,0; 0,2,2,4,2; 2,2,4,4,1; 1,3,3,0,0]

private theorem power5_71 : (shiftMatrix (ZMod 5))^71 = M5_71 := by
  calc
    _ = (shiftMatrix _)^(70+1) := rfl
    _ = _ := by
      rw [pow_add, power5_70, pow_one]
      ext a b
      fin_cases a <;> fin_cases b <;> decide


private def correction : Matrix (Fin 5) (Fin 5) ℤ := !![2,4,1,4,3; 3,0,2,4,2; 2,0,2,4,1; 1,3,1,3,0; 0,1,3,1,3]

private theorem shift_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    (shiftMatrix R).map φ = shiftMatrix S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shiftMatrix]

private theorem matrix_congr_lift {M S : Matrix (Fin 5) (Fin 5) ℤ}
    (hmod : M.map (Int.castRingHom (ZMod 25)) = S.map (Int.castRingHom (ZMod 25))) :
    ∃ E : Matrix (Fin 5) (Fin 5) ℤ, M = S + (25:ℕ) • E := by
  have hdiv (i j : Fin 5) : (25:ℤ) ∣ M i j - S i j := by
    have h := congrArg (fun N : Matrix (Fin 5) (Fin 5) (ZMod 25) => N i j) hmod
    simp only [Matrix.map_apply] at h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).1
    change (Int.castRingHom (ZMod 25)) (M i j - S i j) = 0
    rw [map_sub, h, sub_self]
  choose E hE using hdiv
  refine ⟨E, ?_⟩
  apply Matrix.ext
  intro i j
  change M i j = S i j + (25:ℤ) * E i j
  linarith [hE i j]

private theorem initial_lift : ∃ E : Matrix (Fin 5) (Fin 5) ℤ,
    (shiftMatrix ℤ)^781 = 1 + (5:ℕ) • correction + (25:ℕ) • E := by
  apply matrix_congr_lift
  rw [Matrix.map_pow, shift_map, power25_781]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem lift_power (k : ℕ) : ∃ E : Matrix (Fin 5) (Fin 5) ℤ,
    (shiftMatrix ℤ)^(781*5^k) = 1 + (5^(k+1):ℕ) • (correction + (5:ℕ) • E) := by
  induction k with
  | zero =>
    obtain ⟨E, hE⟩ := initial_lift
    refine ⟨E, ?_⟩
    change (shiftMatrix ℤ)^781 = 1 + (5:ℕ) • (correction + (5:ℕ) • E)
    rw [smul_add, smul_smul, ← add_assoc]
    exact hE
  | succ k ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨G, hG⟩ := binomial_lift (correction + (5:ℕ) • E) (5^k)
    refine ⟨E + G, ?_⟩
    have h₁ : (5:ℕ)^(k+1) = 5*5^k := pow_succ' _ _
    have h₂ : (5:ℕ)^(k+1+1) = 25*5^k := by rw [show k+1+1=k+2 by omega, pow_add]; ring
    rw [Nat.pow_succ, ← Nat.mul_assoc, pow_mul, hE, h₁, hG, h₂]
    simp only [smul_add, add_assoc]

private theorem upper_period (k : ℕ) :
    IsPeriodicPt (fun v => shiftMatrix (ZMod (5^(k+1))) *ᵥ v)
      (781*5^k) (state (5^(k+1)) 0) := by
  obtain ⟨E, hE⟩ := lift_power k
  rw [IsPeriodicPt, IsFixedPt, orbit_matrix]
  let φ := Int.castRingHom (ZMod (5^(k+1)))
  have hz : ((5^(k+1):ℕ) : ZMod (5^(k+1))) = 0 := ZMod.natCast_self _
  have hm : (shiftMatrix (ZMod (5^(k+1))))^(781*5^k) = 1 := by
    rw [← shift_map φ, ← Matrix.map_pow, hE]
    change φ.mapMatrix _ = 1
    rw [map_add, map_one, map_nsmul]
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul, hz, zero_mul, add_zero]
  rw [hm, one_mulVec]

private theorem first_coord {m : ℕ} (M : Matrix (Fin 5) (Fin 5) (ZMod m)) :
    (M *ᵥ state m 0) 0 = M 0 4 := by
  simp [state, f, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem lower_not_period (k : ℕ) :
    ¬ IsPeriodicPt (fun v => shiftMatrix (ZMod (5^(k+2))) *ᵥ v)
      (781*5^k) (state (5^(k+2)) 0) := by
  obtain ⟨E, hE⟩ := lift_power k
  rw [IsPeriodicPt, IsFixedPt, orbit_matrix]
  intro h
  have h0 := congrFun h (0 : Fin 5)
  rw [first_coord] at h0
  let φ := Int.castRingHom (ZMod (5^(k+2)))
  have hmat : (shiftMatrix (ZMod (5^(k+2))))^(781*5^k) =
      (1 + (5^(k+1):ℕ) • (correction + (5:ℕ) • E)).map φ := by
    rw [← shift_map φ, ← Matrix.map_pow, hE]
  rw [hmat] at h0
  have hentry : (1 + (5^(k+1):ℕ) • (correction + (5:ℕ) • E)) 0 4 =
      (5:ℤ)^(k+1) * (3 + 5 * E 0 4) := by
    simp only [Matrix.add_apply, Matrix.smul_apply]
    rw [show (1 : Matrix (Fin 5) (Fin 5) ℤ) 0 4 = 0 by decide, show correction 0 4 = 3 by decide]
    simp
  simp only [Matrix.map_apply, hentry, state, f, Nat.cast_zero] at h0
  have hv : ((5:ℤ)^(k+2)) ∣ (5:ℤ)^(k+1) * (3 + 5 * E 0 4) := by
    have hZ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((5:ℤ)^(k+1) * (3 + 5 * E 0 4)) (5^(k+2))).1
    apply (by push_cast at hZ; exact hZ)
    simpa [φ] using h0
  have hh : (5:ℤ) ∣ 3 + 5 * E 0 4 := by
    rw [show k+2=(k+1)+1 by omega, pow_succ] at hv
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (5:ℤ) ≠ 0))).1 hv
  omega

private theorem base_divisors :
    ∀ p : Fin 782, p.val ∣ 781 → p.val = 781 ∨ p.val ∣ 11 ∨ p.val ∣ 71 := by
  decide +kernel

private theorem base_period : a 5 = 781 := by
  rw [a_eq_period]
  let F := fun v => shiftMatrix (ZMod 5) *ᵥ v
  let v := state 5 0
  let p := minimalPeriod F v
  have hp : p ∣ 781 := by
    have h := upper_period 0
    exact h.minimalPeriod_dvd
  have hpb : p < 782 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hp)
  rcases base_divisors ⟨p,hpb⟩ hp with he | h11 | h71
  · exact he
  · have h := isPeriodicPt_iff_minimalPeriod_dvd.mpr h11
    change IsPeriodicPt F 11 v at h
    rw [IsPeriodicPt, IsFixedPt, orbit_matrix] at h
    have h0 := congrFun h (0 : Fin 5)
    change ((shiftMatrix (ZMod 5))^11 *ᵥ state 5 0) 0 = state 5 0 0 at h0
    rw [first_coord, power5_11] at h0
    exact False.elim ((by decide : M5_11 0 4 ≠ state 5 0 0) h0)
  · have h := isPeriodicPt_iff_minimalPeriod_dvd.mpr h71
    change IsPeriodicPt F 71 v at h
    rw [IsPeriodicPt, IsFixedPt, orbit_matrix] at h
    have h0 := congrFun h (0 : Fin 5)
    change ((shiftMatrix (ZMod 5))^71 *ᵥ state 5 0) 0 = state 5 0 0 at h0
    rw [first_coord, power5_71] at h0
    exact False.elim ((by decide : M5_71 0 4 ≠ state 5 0 0) h0)

theorem OMA.solution : OMA.R_oeis_a106303_R1.H1 := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change a (5^(j+1)) = 781 * 5^j
  let p := a (5^(j+1))
  have hp : IsPeriodicPt (fun v => shiftMatrix (ZMod (5^(j+1))) *ᵥ v) p (state (5^(j+1)) 0) := by
    dsimp [p]
    rw [a_eq_period]
    exact isPeriodicPt_minimalPeriod _ _
  have hd : p ∣ 781*5^j := by
    change a (5^(j+1)) ∣ _
    rw [a_eq_period]
    exact (upper_period j).minimalPeriod_dvd
  have hd5 : 781 ∣ p := by
    have hm := (period_iff (5^(j+1)) p).2 hp
    have h₁ : ∀ i, f (i+p) ≡ f i [MOD 5] :=
      fun i => (hm i).of_dvd (dvd_pow_self _ (by omega))
    have h₂ := ((period_iff 5 p).1 h₁).minimalPeriod_dvd
    rwa [← a_eq_period, base_period] at h₂
  obtain ⟨q, hq⟩ := hd5
  rw [hq] at hd
  have hq' : q ∣ 5^j := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 781) hd
  obtain ⟨u, hu, he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).1 hq'
  have hue : u = j := by
    by_contra hne
    have hper := (period_iff (5^(j+1)) p).2 hp
    have hm : ∀ i, f (i+781*5^u) ≡ f i [MOD 5^(u+2)] := by
      intro i
      rw [hq, he] at hper
      exact (hper i).of_dvd (Nat.pow_dvd_pow _ (by omega))
    exact lower_not_period u ((period_iff _ _).1 hm)
  change p = 781 * 5^j
  rw [hq, he, hue]