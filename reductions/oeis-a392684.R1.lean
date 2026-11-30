import OMAStatements.S_oeis_a392684
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Sun's conjecture on sums with prescribed least common multiple

Source: https://oeis.org/A392684 (Zhi-Wei Sun, January 19, 2026).
Credit: @holoiii. The upstream statement was formalized by @JeremyDevs.

For three summands, fourteen affine families cover every total from 15 on, and
nine small witnesses complete the case. For four summands, fifty-four families
cover all 2160 residue classes from 14 on.
For each count from five to sixty-four there is an explicit witness at the conjectured
lower endpoint. For every count, a witness generates an infinite arithmetic
progression of further totals by shifting the entire consecutive block.
-/

namespace OMA.A392684

private theorem next_coprime (n : ℕ) : n.Coprime (n+1) := by simp

private theorem coprime_four {n : ℕ} (hn : n%2=1) : n.Coprime 4 := by
  have ho : Odd n := ⟨n/2, by omega⟩
  exact Nat.coprime_mul_iff_right.mpr ⟨ho.coprime_two_right, ho.coprime_two_right⟩

/-- Consecutive endpoints can share only 2. Doubling the endpoint divisible by 4
recovers the power of 2 lost in the least common multiple. -/
private theorem product_dvd {t L : ℕ} (ha : t∣L) (hb : t+1∣L) (hc : t+2∣L)
    (h₀ : t%4=0 → 2*t∣L) (h₂ : t%4=2 → 2*(t+2)∣L) : t*(t+1)*(t+2)∣L := by
  have hend : t*(t+2)∣L := by
    by_cases hodd : t%2=1
    · have ho : Odd t := ⟨t/2, by omega⟩
      have hcop : t.Coprime (t+2) := Nat.coprime_self_add_right.mpr ho.coprime_two_right
      exact hcop.mul_dvd_of_dvd_of_dvd ha hc
    let u := t/2
    have ht : t=2*u := by dsimp [u]; omega
    have hv : t+2=2*(u+1) := by omega
    by_cases h4 : t%4=0
    · have hd : 4*u∣L := by simpa only [ht, ←mul_assoc, Nat.reduceMul] using h₀ h4
      have h1 : u+1∣L := (dvd_mul_left (u+1) 2).trans (hv ▸ hc)
      have cp : (4*u).Coprime (u+1) := Nat.coprime_mul_iff_left.mpr
        ⟨(coprime_four (n:=u+1) (by omega)).symm, next_coprime u⟩
      have h := cp.mul_dvd_of_dvd_of_dvd hd h1
      convert h using 1
      rw [ht]
      ring
    · have hd : 4*(u+1)∣L := by simpa only [hv, ←mul_assoc, Nat.reduceMul] using h₂ (by omega)
      have h1 : u∣L := (dvd_mul_left u 2).trans (ht ▸ ha)
      have cp : u.Coprime (4*(u+1)) := Nat.coprime_mul_iff_right.mpr
        ⟨coprime_four (by omega), next_coprime u⟩
      have h := cp.mul_dvd_of_dvd_of_dvd h1 hd
      convert h using 1
      rw [ht]
      ring
  have cp : (t*(t+2)).Coprime (t+1) :=
    Nat.coprime_mul_iff_left.mpr ⟨next_coprime t, (next_coprime (t+1)).symm⟩
  simpa only [mul_right_comm] using cp.mul_dvd_of_dvd_of_dvd hend hb

/-- The affine family with multipliers `a`, `b`, `c` and parameter `t`. -/
theorem triple_family {a b c t : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : 0<t)
    (hA : a ∣ (t+1)*(t+2)) (hB : b ∣ t*(t+2)) (hC : c ∣ t*(t+1))
    (he : t%4=0 → 2∣a) (he' : t%4=2 → 2∣c) :
    (∃ y : Fin 3 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (a*t+b*(t+1)+c*(t+2)) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 3, (s+j)) := by
  let x : Fin 3 → ℕ := ![a*t, b*(t+1), c*(t+2)]
  let L := Finset.univ.lcm x
  refine ⟨x, ?_, ?_, t, ht, ?_⟩
  · intro i
    fin_cases i
    · exact Nat.mul_pos ha ht
    · exact Nat.mul_pos hb (by omega)
    · exact Nat.mul_pos hc (by omega)
  · simp [x, Fin.sum_univ_succ, Nat.add_assoc]
  have h0 : a*t∣L := Finset.dvd_lcm (Finset.mem_univ (0:Fin 3)) (f:=x)
  have h1 : b*(t+1)∣L := Finset.dvd_lcm (Finset.mem_univ (1:Fin 3)) (f:=x)
  have h2 : c*(t+2)∣L := Finset.dvd_lcm (Finset.mem_univ (2:Fin 3)) (f:=x)
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, add_zero, one_mul]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j _
    fin_cases j
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left t hA
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+1) hB
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+2) hC
  · exact product_dvd ((dvd_mul_left t a).trans h0) ((dvd_mul_left (t+1) b).trans h1)
      ((dvd_mul_left (t+2) c).trans h2) (fun h => (Nat.mul_dvd_mul_right (he h) t).trans h0)
      (fun h => (Nat.mul_dvd_mul_right (he' h) (t+2)).trans h2)

end OMA.A392684

namespace OMA.A392684

set_option maxRecDepth 3500 in
set_option maxHeartbeats 4000000 in
/-- Every integer `n ≥ 6` splits into three positive integers whose least common multiple
is a product of three consecutive positive integers. -/
theorem representation_three {n : ℕ} (hn : 6 ≤ n) : (∃ y : Fin 3 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = n ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 3, (s+j)) := by
  let Multipliers : Type := ℕ × ℕ × ℕ

  -- A nine-bit word selects the three multipliers for a residue class.
  let packets : List ℕ := [
    0x25e24928ac9225924a4522497094b228924a64931144a24a25228a,
    0x64a25144e25a25228a24e25924a45224924a4b228a44e24a25144a,
    0x4b228924a64a25144a24a25228ac9224924a45130964a24a28a44a,
    0x45224924e4b228a44a24e25144a25a24928ac9225924e45224964a,
    0xc9624924a45224964a24a28a50964a25144a25931228a24a25924a,
    0x25a24928ac9225924a45624964a4b228924a64a25144e24a25228a,
    0x64e25144a25a25228a24a25930945224924a4b228a44a24a25144a,
    0x4b228924e64a25144a24e25228ac9224924a45224964e24a28a44a,
    0x45624924a4b228a44a24a25150925a24928ac9131924a45224964a,
    0xc9224924e45224964a24a28a44a64a25144a25a25228a24a25924a,
    0x25e24928ac9225924a4522497094b228924a64931144a24a25228a,
    0x64a25144e25a25228a24e25924a45224924a4b228a44e24a25144a,
    0x4b228924a64a25144a24a25228ac9224924a45130964a24a28a44a,
    0x45224924e4b228a44a24e25144a25a24928ac9225924e45224964a,
    0xc9624924a45224964a24a28a50964a25144a25931228a24a25924a,
    0x25a24928ac9225924a45624964a4b228924a64a25144e24a25228a,
    0x64e25144a25a25228a24a25930945224924a4b228a44a24a25144a,
    0x4b228924e64a25144a24e25228ac9224924a45224964e24a28a44a,
    0x45624924a4b228a44a24a25150925a24928ac9131924a45224964a,
    0xc9224924e45224964a24a28a44a64a25144a25a25228a24a25924a]
  let family (i : Fin 480) : Multipliers :=
    let f := (packets[i.val/24]?.getD 0) >>> (9*(i.val%24))
    (f%8, (f/8)%8, (f/64)%8)
  let slope (f : Multipliers) := f.1 + f.2.1 + f.2.2
  let period (f : Multipliers) := 480 / slope f
  let start (f : Multipliers) (n : ℕ) := (n - f.2.1 - 2*f.2.2) / slope f

  let Fits (f : Multipliers) (n : ℕ) : Prop :=
    let (a,b,c) := f
    let t := start f n
    let p := period f
    0<a ∧ 0<b ∧ 0<c ∧ 0<t ∧ p*(a+b+c)=480 ∧ a∣p ∧ b∣p ∧ c∣p ∧ 4∣p ∧
      a*t+b*(t+1)+c*(t+2)=n ∧ a∣(t+1)*(t+2) ∧ b∣t*(t+2) ∧ c∣t*(t+1) ∧
      (t%4=0 → 2∣a) ∧ (t%4=2 → 2∣c)

  let inst (f : Multipliers) (n : ℕ) : Decidable (Fits f n) := by
    obtain ⟨a,b,c⟩ := f
    unfold Fits
    infer_instance
  have residue_check : ∀ i : Fin 480, Fits (family i) (15+i.val) := by decide

  have family_progression {f : Multipliers} {n : ℕ} (hf : Fits f n) (k : ℕ) :
      (∃ y : Fin 3 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (n + 480*k) ∧
          ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 3, (s+j)) := by
    obtain ⟨a,b,c⟩ := f
    let t := start (a,b,c) n
    let p := period (a,b,c)
    obtain ⟨ha,hb,hc,ht,hp,hpa,hpb,hpc,hp₄,hs,hA,hB,hC,he,he'⟩ := hf
    change p*(a+b+c) = 480 at hp
    change a*t+b*(t+1)+c*(t+2) = n at hs
    let z := t + p*k
    have hmod : z ≡ t [MOD p] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
    have ma := hmod.of_dvd hpa
    have mb := hmod.of_dvd hpb
    have mc := hmod.of_dvd hpc
    have m4 : z%4 = t%4 := hmod.of_dvd hp₄
    have da : a∣(z+1)*(z+2) := Nat.modEq_zero_iff_dvd.mp (((ma.add_right 1).mul (ma.add_right 2)).trans hA.modEq_zero_nat)
    have db : b∣z*(z+2) := Nat.modEq_zero_iff_dvd.mp ((mb.mul (mb.add_right 2)).trans hB.modEq_zero_nat)
    have dc : c∣z*(z+1) := Nat.modEq_zero_iff_dvd.mp ((mc.mul (mc.add_right 1)).trans hC.modEq_zero_nat)
    have h := triple_family ha hb hc (t:=z) (by dsimp [z]; omega) da db dc
      (fun h => he (m4 ▸ h)) (fun h => he' (m4 ▸ h))
    convert h using 1
    rw [←hs, ←hp]
    dsimp [z]
    ring

  by_cases hsmall : n < 15
  · interval_cases n
    · exact ⟨![1,2,3], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![2,2,3], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,1,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,2,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,3,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![2,3,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![1,3,8], by decide, by decide, 2, by decide, by decide⟩
    · exact ⟨![1,6,6], by decide, by decide, 1, by decide, by decide⟩
    · exact ⟨![2,6,6], by decide, by decide, 1, by decide, by decide⟩
  · let i : Fin 480 := ⟨(n-15)%480, Nat.mod_lt _ (by decide)⟩
    have h := residue_check i
    have eq : n = (15+i.val)+480*((n-15)/480) := by dsimp [i]; omega
    rw [eq]
    exact family_progression (f:=family i) h _

end OMA.A392684

namespace OMA.A392684

private theorem val_bound {p x a L : ℕ} (hx : 0<x) (ha : 0<a) (hL : 0<L) (hz : a*x∣L) :
    x.factorization p ≤ L.factorization p ∧
    (p.Prime → p∣a → x.factorization p+1 ≤ L.factorization p) := by
  have h := (Nat.factorization_le_iff_dvd (Nat.mul_pos ha hx).ne' hL.ne').mpr hz p
  simp only [Nat.factorization_mul ha.ne' hx.ne', Finsupp.add_apply] at h
  refine ⟨by omega, fun hprime hd => ?_⟩
  have := hprime.factorization_pos_of_dvd ha.ne' hd
  omega

private theorem val_small {p x : ℕ} (hp : p.Prime) (hx : 0<x) :
    (¬p∣x → x.factorization p=0) ∧ (¬p^2∣x → x.factorization p≤1) := by
  refine ⟨Nat.factorization_eq_zero_of_not_dvd, fun h => ?_⟩
  rw [hp.pow_dvd_iff_le_factorization hx.ne'] at h
  omega

private theorem no_overlap {p x h : ℕ} (hp : h<p) (hh : 0<h)
    (hx : x.factorization p≠0) : (x+h).factorization p=0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have hdiv := (Nat.dvd_add_iff_right (Nat.dvd_of_factorization_pos hx)).mpr hd
  exact (Nat.not_le.mpr hp) (Nat.le_of_dvd hh hdiv)

private theorem four_product_dvd {a b c d t L : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ht : 0<t) (hL : 0<L)
    (h0 : a*t∣L) (h1 : b*(t+1)∣L) (h2 : c*(t+2)∣L) (h3 : d*(t+3)∣L)
    (e0 : t%4=0 → 2∣a) (e1 : t%4=3 → 2∣b) (e2 : t%4=2 → 2∣c) (e3 : t%4=1 → 2∣d)
    (v0 : t%9=0 → 3∣a) (v1 : t%9=3 → 3∣a ∨ 3∣d) (v2 : t%9=6 → 3∣d) :
    t*(t+1)*(t+2)*(t+3)∣L := by
  apply (Nat.factorization_le_iff_dvd (by positivity) hL.ne').mp
  intro p
  by_cases prime : p.Prime
  · rw [Nat.factorization_mul (a:=t*(t+1)*(t+2)) (by positivity) (by positivity),
      Nat.factorization_mul (a:=t*(t+1)) (by positivity) (by positivity),
      Nat.factorization_mul ht.ne' (by positivity)]
    simp only [Finsupp.add_apply]
    have ⟨A,A'⟩ := val_bound (p:=p) ht ha hL h0
    have ⟨B,B'⟩ := val_bound (p:=p) (by omega) hb hL h1
    have ⟨C,C'⟩ := val_bound (p:=p) (by omega) hc hL h2
    have ⟨D,D'⟩ := val_bound (p:=p) (by omega) hd hL h3
    have A₂ := val_small prime ht
    have B₂ := val_small prime (show 0<t+1 by omega)
    have C₂ := val_small prime (show 0<t+2 by omega)
    have D₂ := val_small prime (show 0<t+3 by omega)
    by_cases p2 : p=2
    · subst p
      rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with h|h|h|h
      · have htop := A' prime (e0 h)
        have hz1 := B₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        have hone := C₂.2 (by norm_num; omega)
        clear * - htop hone hz1 hz3
        omega
      · have htop := D' prime (e3 h)
        have hz0 := A₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        have hone := B₂.2 (by norm_num; omega)
        clear * - htop hone hz0 hz2
        omega
      · have htop := C' prime (e2 h)
        have hz1 := B₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        have hone := A₂.2 (by norm_num; omega)
        clear * - htop hone hz1 hz3
        omega
      · have htop := B' prime (e1 h)
        have hz0 := A₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        have hone := D₂.2 (by norm_num; omega)
        clear * - htop hone hz0 hz2
        omega
    by_cases p3 : p=3
    · subst p
      rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
      · have hz1 := B₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        rcases (show t%9=0 ∨ t%9=3 ∨ t%9=6 by omega) with h9|h9|h9
        · have htop := A' prime (v0 h9)
          have hone := D₂.2 (by norm_num; omega)
          clear * - htop hone hz1 hz2
          omega
        · rcases v1 h9 with h3|h3
          · have htop := A' prime h3
            have hone := D₂.2 (by norm_num; omega)
            clear * - htop hone hz1 hz2
            omega
          · have htop := D' prime h3
            have hone := A₂.2 (by norm_num; omega)
            clear * - htop hone hz1 hz2
            omega
        · have htop := D' prime (v2 h9)
          have hone := A₂.2 (by norm_num; omega)
          clear * - htop hone hz1 hz2
          omega
      · have hz0 := A₂.1 (by omega)
        have hz1 := B₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        clear * - C hz0 hz1 hz3
        omega
      · have hz0 := A₂.1 (by omega)
        have hz2 := C₂.1 (by omega)
        have hz3 := D₂.1 (by omega)
        clear * - B hz0 hz2 hz3
        omega
    have hp : 3<p := by have := prime.two_le; omega
    have h01 := no_overlap (x:=t) (show 1<p by omega) (by decide)
    have h02 := no_overlap (x:=t) (show 2<p by omega) (by decide)
    have h03 := no_overlap (x:=t) (show 3<p by omega) (by decide)
    have h12 := no_overlap (x:=t+1) (show 1<p by omega) (by decide)
    have h13 := no_overlap (x:=t+1) (show 2<p by omega) (by decide)
    have h23 := no_overlap (x:=t+2) (show 1<p by omega) (by decide)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h12 h13 h23
    clear * - A B C D h01 h02 h03 h12 h13 h23
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

/-- Four successive block factors share only the primes 2 and 3. The supplied
multipliers restore those shared powers in the least common multiple. -/
theorem four_family {a b c d t : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ht : 0<t)
    (hA : a∣(t+1)*(t+2)*(t+3)) (hB : b∣t*(t+2)*(t+3))
    (hC : c∣t*(t+1)*(t+3)) (hD : d∣t*(t+1)*(t+2))
    (e0 : t%4=0 → 2∣a) (e1 : t%4=3 → 2∣b) (e2 : t%4=2 → 2∣c) (e3 : t%4=1 → 2∣d)
    (v0 : t%9=0 → 3∣a) (v1 : t%9=3 → 3∣a ∨ 3∣d) (v2 : t%9=6 → 3∣d) :
    (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (a*t+b*(t+1)+c*(t+2)+d*(t+3)) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
  let x : Fin 4 → ℕ := ![a*t,b*(t+1),c*(t+2),d*(t+3)]
  let L := Finset.univ.lcm x
  refine ⟨x, ?_, ?_, t, ht, ?_⟩
  · intro i
    fin_cases i <;> simp [x,ha,hb,hc,hd,ht]
  · simp [x, Fin.sum_univ_succ, Nat.add_assoc]
  have h0 : a*t∣L := Finset.dvd_lcm (Finset.mem_univ (0:Fin 4)) (f:=x)
  have h1 : b*(t+1)∣L := Finset.dvd_lcm (Finset.mem_univ (1:Fin 4)) (f:=x)
  have h2 : c*(t+2)∣L := Finset.dvd_lcm (Finset.mem_univ (2:Fin 4)) (f:=x)
  have h3 : d*(t+3)∣L := Finset.dvd_lcm (Finset.mem_univ (3:Fin 4)) (f:=x)
  have hL : 0<L := by
    by_contra! hz
    have h := (Finset.lcm_eq_zero_iff.mp (by simpa [L] using Nat.eq_zero_of_le_zero hz : Finset.univ.lcm x = 0))
    obtain ⟨i, _, hi⟩ := h
    fin_cases i <;> simp [x,ha.ne',hb.ne',hc.ne',hd.ne',ht.ne'] at hi
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, add_zero, one_mul]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j _
    fin_cases j
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left t hA
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+1) hB
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+2) hC
    · simpa [x, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_dvd_mul_left (t+3) hD
  · exact four_product_dvd ha hb hc hd ht hL h0 h1 h2 h3 e0 e1 e2 e3 v0 v1 v2

end OMA.A392684

namespace OMA.A392684

/-- A finite simultaneous check of the four multiplier conditions on a block
of 24 consecutive sums also certifies all translates by 2160. Each 20-bit
word stores four coefficients of five bits each. -/
private theorem four_batch (N w : ℕ) (checked : ∀ i : Fin 24,
      let f := w >>> (20*i.val)
      let a := f%32
      let b := (f/32)%32
      let c := (f/1024)%32
      let d := (f/32768)%32
      let t := (N+i.val-b-2*c-3*d)/(a+b+c+d)
      let p := 2160/(a+b+c+d)
      0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      0<t ∧ p*(a+b+c+d)=2160 ∧ a∣p ∧ b∣p ∧
      c∣p ∧ d∣p ∧ 4∣p ∧ 9∣p ∧
      a*t+b*(t+1)+c*(t+2)+d*(t+3)=N+i.val ∧ a∣(t+1)*(t+2)*(t+3) ∧ b∣t*(t+2)*(t+3) ∧ c∣t*(t+1)*(t+3) ∧
      d∣t*(t+1)*(t+2) ∧ (t%4=0 → 2∣a) ∧ (t%4=3 → 2∣b) ∧ (t%4=2 → 2∣c) ∧
      (t%4=1 → 2∣d) ∧ (t%9=0 → 3∣a) ∧ (t%9=3 → 3∣a ∨ 3∣d) ∧ (t%9=6 → 3∣d)) (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (N+i.val+2160*q) ∧
          ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
  let f := w >>> (20*i.val)
  let a := f%32
  let b := (f/32)%32
  let c := (f/1024)%32
  let d := (f/32768)%32
  let t := (N+i.val-b-2*c-3*d)/(a+b+c+d)
  let p := 2160/(a+b+c+d)
  have key : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧
      0<t ∧ p*(a+b+c+d)=2160 ∧ a∣p ∧ b∣p ∧
      c∣p ∧ d∣p ∧ 4∣p ∧ 9∣p ∧
      a*t+b*(t+1)+c*(t+2)+d*(t+3)=N+i.val ∧ a∣(t+1)*(t+2)*(t+3) ∧ b∣t*(t+2)*(t+3) ∧ c∣t*(t+1)*(t+3) ∧
      d∣t*(t+1)*(t+2) ∧ (t%4=0 → 2∣a) ∧ (t%4=3 → 2∣b) ∧ (t%4=2 → 2∣c) ∧
      (t%4=1 → 2∣d) ∧ (t%9=0 → 3∣a) ∧ (t%9=3 → 3∣a ∨ 3∣d) ∧ (t%9=6 → 3∣d) := checked i
  obtain ⟨ha,hb,hc,hd,ht,hP,hpa,hpb,hpc,hpd,hp₄,hp₉,hs,hA,hB,hC,hD,e0,e1,e2,e3,v0,v1,v2⟩ := key
  let z := t+p*q
  have hmod : z ≡ t [MOD p] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have ma := hmod.of_dvd hpa
  have mb := hmod.of_dvd hpb
  have mc := hmod.of_dvd hpc
  have md := hmod.of_dvd hpd
  have m4 : z%4=t%4 := hmod.of_dvd hp₄
  have m9 : z%9=t%9 := hmod.of_dvd hp₉
  have da := Nat.modEq_zero_iff_dvd.mp ((((ma.add_right 1).mul (ma.add_right 2)).mul (ma.add_right 3)).trans hA.modEq_zero_nat)
  have db := Nat.modEq_zero_iff_dvd.mp (((mb.mul (mb.add_right 2)).mul (mb.add_right 3)).trans hB.modEq_zero_nat)
  have dc := Nat.modEq_zero_iff_dvd.mp (((mc.mul (mc.add_right 1)).mul (mc.add_right 3)).trans hC.modEq_zero_nat)
  have dd := Nat.modEq_zero_iff_dvd.mp (((md.mul (md.add_right 1)).mul (md.add_right 2)).trans hD.modEq_zero_nat)
  have hz := four_family ha hb hc hd (t:=z) (by dsimp [z]; omega) da db dc dd
    (fun h => e0 (m4 ▸ h)) (fun h => e1 (m4 ▸ h)) (fun h => e2 (m4 ▸ h)) (fun h => e3 (m4 ▸ h))
    (fun h => v0 (m9 ▸ h)) (fun h => v1 (m9 ▸ h)) (fun h => v2 (m9 ▸ h))
  convert hz using 1
  rw [←hs,←hP]
  dsimp only [z]
  ring

private theorem batch0 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (14+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 14 0x3044630842188433044310422088220844211028104c6108c21106111042110231088210821104830884108822104260882110821104411042210421 (by decide) i q

private theorem batch1 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (38+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 38 0x304223084210426304431042208822084421088230826104410884131086084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch2 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (62+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 62 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108212104208841088223044611042110231088210c2418826 (by decide) i q

private theorem batch3 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (86+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 86 0x188c43084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105041102810821104411042218826 (by decide) i q

private theorem batch4 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (110+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 110 0x3104310846210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch5 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (134+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 134 0x3044630842188433044330821118423042220844104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch6 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (158+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 158 0x304223084210426304431042208822084421088230826108c2084c2104c3104263084210821198220884108822310430844110821104411042218826 (by decide) i q

private theorem batch7 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (182+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 182 0x1884330842308263044310422088220844208821188861044108841104c6084423084230422310861182111842304461104210821104411042218826 (by decide) i q

private theorem batch8 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (206+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 206 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318223108610426108c20844618826 (by decide) i q

private theorem batch9 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (230+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 230 0x310433084230c44304431042208822084421104218843108c23082108441318221084610821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch10 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (254+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 254 0x304463084218843304431042208822084423108622022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch11 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (278+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 278 0x304223084210426304432046211042184821088230826104410884131086084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch12 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (302+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 302 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821198220884108822304461104210821104411042218826 (by decide) i q

private theorem batch13 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (326+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 326 0x2086610846188863044310422088220844208441304221044108841308260844230842184821088208c8211842318222084410821104411042218826 (by decide) i q

private theorem batch14 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (350+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 350 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch15 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (374+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 374 0x3044630842188433044310422088220844211028104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch16 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (398+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 398 0x304223084210426304431042208822084421088230826104410884124846084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch17 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (422+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 422 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108213108608841088223044611042110231088210c2418826 (by decide) i q

private theorem batch18 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (446+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 446 0x208663084218886304431042208822084420844130422108c21042630826304461104210821108820884108822105043108610821104411042218826 (by decide) i q

private theorem batch19 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (470+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 470 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch20 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (494+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 494 0x304463084218843304433082111842304223108622022104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch21 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (518+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 518 0x304223084210426304431042208822084421088230826108c2084c231086104263084210821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch22 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (542+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 542 0x1884310846308263044310422088220844208821188861044108841104c6084423084230422198221182111842304461104210821104411042218826 (by decide) i q

private theorem batch23 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (566+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 566 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822105041102810426108c20844618826 (by decide) i q

private theorem batch24 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (590+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 590 0x310433084230c44304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch25 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (614+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 614 0x304463084218843304431042208822084421102822022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch26 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (638+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 638 0x304223084210426304432046211042184821088230826104410884110884084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch27 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (662+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 662 0x188433084230826304431042208822084420882118886108c218843104c3310431084610821310860884108822304461104210821104411042218826 (by decide) i q

private theorem batch28 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (686+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 686 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318223108610821104411042218826 (by decide) i q

private theorem batch29 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (710+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 710 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch30 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (734+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 734 0x3044630842188433044310422088220844231086104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch31 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (758+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 758 0x304221084610426304431042208822084421088230826104410884131086084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch32 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (782+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 782 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108212104208841088223044611042110231088210c2418826 (by decide) i q

private theorem batch33 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (806+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 806 0x208663084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105041102810821104411042218826 (by decide) i q

private theorem batch34 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (830+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 830 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch35 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (854+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 854 0x3044630842188433044330821118423042220844104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch36 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (878+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 878 0x304223084210426304431042208822084421088230826108c2084c2104c3104261084610821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch37 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (902+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 902 0x1884330842308263044310422088220844208821188861044108841104c3084423084230422310861182111842304461104210821104411042218826 (by decide) i q

private theorem batch38 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (926+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 926 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318223108610426108c20844618826 (by decide) i q

private theorem batch39 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (950+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 950 0x310433084221843304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch40 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (974+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 974 0x304461084618843304431042208822084423108622022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch41 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (998+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 998 0x304223084210426304432046211042184821088230826104410884131086084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch42 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1022+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1022 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821198220884108822304461104210821104411042218826 (by decide) i q

private theorem batch43 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1046+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1046 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318222084410821104411042218826 (by decide) i q

private theorem batch44 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1070+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1070 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch45 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1094+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1094 0x3044630842188433044310422088220844211028104c6108c21106111042110231088210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch46 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1118+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1118 0x3042230842104263044310422088220844210882308261044108841104c3084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch47 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1142+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1142 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108213108608841088223044611042110231088210c2418826 (by decide) i q

private theorem batch48 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1166+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1166 0x188c43084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105043108610821104411042218826 (by decide) i q

private theorem batch49 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1190+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1190 0x3104310846210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch50 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1214+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1214 0x3044630842188433044330821118423042231086104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch51 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1238+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1238 0x304223084210426304431042208822084421088230826108c2084c231086104263084210821198220884108822310430844110821104411042218826 (by decide) i q

private theorem batch52 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1262+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1262 0x1884330842308263044310422088220844208821188861044108841104c6084423084230422198221182111842304461104210821104411042218826 (by decide) i q

private theorem batch53 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1286+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1286 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318221102810426108c20844618826 (by decide) i q

private theorem batch54 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1310+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1310 0x310433084230c44304431042208822084421104218843108c23082108441318221084610821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch55 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1334+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1334 0x304463084218843304431042208822084421102822022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch56 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1358+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1358 0x304223084210426304432046211042184821088230826104410884110884084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch57 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1382+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1382 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821310860884108822304461104210821104411042218826 (by decide) i q

private theorem batch58 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1406+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1406 0x2086610846188863044310422088220844208441304221044108841308260844230842184821088208c8211842318223108610821104411042218826 (by decide) i q

private theorem batch59 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1430+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1430 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch60 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1454+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1454 0x3044630842188433044310422088220844231086104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch61 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1478+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1478 0x304223084210426304431042208822084421088230826104410884131086084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch62 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1502+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1502 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108212104208841088223044611042110231088210c2418826 (by decide) i q

private theorem batch63 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1526+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1526 0x208663084218886304431042208822084420844130422108c21042630826304461104210821108820884108822105041102810821104411042218826 (by decide) i q

private theorem batch64 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1550+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1550 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch65 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1574+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1574 0x304463084218843304433082111842304222084422022104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch66 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1598+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1598 0x304223084210426304431042208822084421088230826108c2084c2104c3104263084210821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch67 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1622+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1622 0x1884310846308263044310422088220844208821188861044108841104c6084423084230422310861182111842304461104210821104411042218826 (by decide) i q

private theorem batch68 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1646+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1646 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822105043108610426108c20844618826 (by decide) i q

private theorem batch69 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1670+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1670 0x310433084230c44304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch70 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1694+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1694 0x304463084218843304431042208822084423108622022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch71 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1718+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1718 0x304223084210426304432046211042184821088230826104410884131086084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch72 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1742+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1742 0x188433084230826304431042208822084420882118886108c218843104c331043108461082130a440884108822304461104210821104411042218826 (by decide) i q

private theorem batch73 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1766+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1766 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318222084410821104411042218826 (by decide) i q

private theorem batch74 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1790+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1790 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

private theorem batch75 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1814+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1814 0x3044630842188433044310422088220844211028104c6108c21106111042110233084210821304460884108822104260882110821104411042218826 (by decide) i q

private theorem batch76 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1838+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1838 0x3042210846104263044310422088220844210882308261044108841104c3084423084218886198221884311842310430844110821104411042218826 (by decide) i q

private theorem batch77 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1862+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1862 0x18843308423082630443084c2118422086608821188861044108841104c60844230842108213108608841088223044611042110231088210c2418826 (by decide) i q

private theorem batch78 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1886+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1886 0x208663084218886304431042208822084420844130422108c21042630826304463084210821108820884108822105043108610821104411042218826 (by decide) i q

private theorem batch79 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1910+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1910 0x3104330842210c13044310422088220844211042188431044108841084410844230842104c6088210844611842188431088210821104411042218826 (by decide) i q

private theorem batch80 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1934+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1934 0x3044630842188433044330821118423042231086104c6104410884111042084423084210821304460884108822104260882118886108c21848218826 (by decide) i q

private theorem batch81 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1958+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1958 0x304223084210426304431042208822084421088230826108c2084c231086104261084610821318220884108822310430844110821104411042218826 (by decide) i q

private theorem batch82 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (1982+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 1982 0x1884330842308263044310422088220844208821188861044108841104c3084423084230422198221182111842304461104210821104411042218826 (by decide) i q

private theorem batch83 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2006+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2006 0x98843084218886304431102311842310430844130422104410884130826084423084210821108820884108822318221102810426108c20844618826 (by decide) i q

private theorem batch84 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2030+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2030 0x310433084221843304431042208822084421104218843108c23082108441318223084210821088210884108822188431088210821104411042218826 (by decide) i q

private theorem batch85 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2054+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2054 0x304461084618843304431042208822084421102822022104410884111042084423084230826304463042211842104260882110821104411042218826 (by decide) i q

private theorem batch86 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2078+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2078 0x304223084210426304432046211042184821088230826104410884110884084423084210821318220884108822310430844130c44108c21182118826 (by decide) i q

private theorem batch87 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2102+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2102 0x188433084230826304431042208822084420882118886108c218843104c3310433084210821310860884108822304461104210821104411042218826 (by decide) i q

private theorem batch88 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2126+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2126 0x2086630842188863044310422088220844208441304221044108841308260844230842184821088208c8211842318223108610821104411042218826 (by decide) i q

private theorem batch89 (i : Fin 24) (q : ℕ) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2150+i.val+2160*q) ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) :=
  four_batch 2150 0x310433084230c44304431042611842304461104218843104410884108441084423084210821088210884108822188431088230826108c23042218826 (by decide) i q

/-- Every integer `n ≥ 14` is the sum of four positive integers whose least
common multiple is a product of four consecutive positive integers. -/
theorem representation_four {n : ℕ} (hn : 14≤n) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = n ∧
    ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
  let r := (n-14)%2160
  let q := (n-14)/2160
  let box : Fin 90 := ⟨r/24,by dsimp [r]; omega⟩
  let j : Fin 24 := ⟨r%24,Nat.mod_lt _ (by decide)⟩
  have pack (box : Fin 90) : (∃ y : Fin 4 → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (14+24*box.val+j.val+2160*q) ∧
      ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range 4, (s+j)) := by
    fin_cases box
    · exact batch0 j q
    · exact batch1 j q
    · exact batch2 j q
    · exact batch3 j q
    · exact batch4 j q
    · exact batch5 j q
    · exact batch6 j q
    · exact batch7 j q
    · exact batch8 j q
    · exact batch9 j q
    · exact batch10 j q
    · exact batch11 j q
    · exact batch12 j q
    · exact batch13 j q
    · exact batch14 j q
    · exact batch15 j q
    · exact batch16 j q
    · exact batch17 j q
    · exact batch18 j q
    · exact batch19 j q
    · exact batch20 j q
    · exact batch21 j q
    · exact batch22 j q
    · exact batch23 j q
    · exact batch24 j q
    · exact batch25 j q
    · exact batch26 j q
    · exact batch27 j q
    · exact batch28 j q
    · exact batch29 j q
    · exact batch30 j q
    · exact batch31 j q
    · exact batch32 j q
    · exact batch33 j q
    · exact batch34 j q
    · exact batch35 j q
    · exact batch36 j q
    · exact batch37 j q
    · exact batch38 j q
    · exact batch39 j q
    · exact batch40 j q
    · exact batch41 j q
    · exact batch42 j q
    · exact batch43 j q
    · exact batch44 j q
    · exact batch45 j q
    · exact batch46 j q
    · exact batch47 j q
    · exact batch48 j q
    · exact batch49 j q
    · exact batch50 j q
    · exact batch51 j q
    · exact batch52 j q
    · exact batch53 j q
    · exact batch54 j q
    · exact batch55 j q
    · exact batch56 j q
    · exact batch57 j q
    · exact batch58 j q
    · exact batch59 j q
    · exact batch60 j q
    · exact batch61 j q
    · exact batch62 j q
    · exact batch63 j q
    · exact batch64 j q
    · exact batch65 j q
    · exact batch66 j q
    · exact batch67 j q
    · exact batch68 j q
    · exact batch69 j q
    · exact batch70 j q
    · exact batch71 j q
    · exact batch72 j q
    · exact batch73 j q
    · exact batch74 j q
    · exact batch75 j q
    · exact batch76 j q
    · exact batch77 j q
    · exact batch78 j q
    · exact batch79 j q
    · exact batch80 j q
    · exact batch81 j q
    · exact batch82 j q
    · exact batch83 j q
    · exact batch84 j q
    · exact batch85 j q
    · exact batch86 j q
    · exact batch87 j q
    · exact batch88 j q
    · exact batch89 j q
  have eq : n = 14+24*box.val+j.val+2160*q := by dsimp [box,j,q,r]; omega
  exact eq ▸ pack box

end OMA.A392684

namespace OMA.A392684

private lemma prod_dvd_common {ι : Type} [DecidableEq ι] (g : ι → ℕ) (s : Finset ι)
    (cp : ∀ i j, i ≠ j → (g i).Coprime (g j)) {L : ℕ} (divs : ∀ i ∈ s, g i ∣ L) :
    (∏ i ∈ s, g i) ∣ L := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hcp : (g i).Coprime (∏ j ∈ s, g j) :=
      Nat.coprime_prod_right_iff.mpr (fun j hj => cp i j (by rintro rfl; exact hi hj))
    exact hcp.mul_dvd_of_dvd_of_dvd (divs i (Finset.mem_insert_self ..))
      (ih (fun j hj => divs j (Finset.mem_insert_of_mem hj)))

/-- A common block shift preserves all least-common-multiple constraints. -/
theorem lift_representation {k n t : ℕ} {x : Fin k → ℕ} (hx : ∀ i, 0 < x i)
    (hs : ∑ i, x i = n) (ht : 0<t)
    (hl : Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j)) (q : ℕ) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (n+(∑ i, x i * (k.factorial*(∏ j ∈ Finset.range k, (t+j))*((∏ j ∈ Finset.range k, (t+j))/(t+i.val))))*q) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  let P := ∏ j ∈ Finset.range k, (t+j)
  let M := k.factorial * P * P
  let h (i : Fin k) := t+i.val
  let c (i : Fin k) := k.factorial*P*(P/(t+i.val))
  let g (i : Fin k) := 1 + c i*q
  have hd (i : Fin k) : h i ∣ P :=
    Finset.dvd_prod_of_mem (fun j => t+j) (Finset.mem_range.mpr i.isLt)
  have hc (i : Fin k) : h i * c i = M := by
    change h i * (k.factorial*P*(P/h i)) = k.factorial*P*P
    rw [show h i * (k.factorial*P*(P/h i)) = (k.factorial*P)*((P/h i)*h i) by ring,
      Nat.div_mul_cancel (hd i)]
  have shifted (i : Fin k) : h i*g i = t+M*q+i.val := by
    dsimp [g]
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,hc]
    dsimp [h]
    omega
  have cpP (i : Fin k) : P.Coprime (g i) := by
    change P.Coprime (1 + k.factorial*P*(P/h i)*q)
    rw [show k.factorial*P*(P/h i)*q = (k.factorial*(P/h i)*q)*P by ring]
    simp [Nat.coprime_add_mul_right_right]
  have cpB (i : Fin k) : k.factorial.Coprime (g i) := by
    change k.factorial.Coprime (1 + k.factorial*P*(P/h i)*q)
    rw [show k.factorial*P*(P/h i)*q = (P*(P/h i)*q)*k.factorial by ring]
    simp [Nat.coprime_add_mul_right_right]
  have cp_lt (i j : Fin k) (hij : i.val < j.val) : (g i).Coprime (g j) := by
    let a := (g i).gcd (g j)
    have ai : a ∣ g i := Nat.gcd_dvd_left ..
    have aj : a ∣ g j := Nat.gcd_dvd_right ..
    have ui : a ∣ t+M*q+i.val := shifted i ▸ ai.trans (dvd_mul_left ..)
    have uj : a ∣ t+M*q+j.val := shifted j ▸ aj.trans (dvd_mul_left ..)
    have sub := Nat.dvd_sub uj ui
    have ab : a ∣ k.factorial :=
      (show a ∣ j.val-i.val by simpa only [Nat.add_sub_add_left] using sub).trans
        (Nat.dvd_factorial (by omega) (by omega))
    have one := Nat.dvd_gcd ab ai
    rw [show k.factorial.gcd (g i) = 1 from cpB i] at one
    exact Nat.eq_one_of_dvd_one one
  have cp (i j : Fin k) (ne : i ≠ j) : (g i).Coprime (g j) := by
    rcases lt_or_gt_of_ne ne with hij|hij
    · exact cp_lt i j hij
    · exact (cp_lt j i hij).symm
  let y i := x i*g i
  let L := Finset.univ.lcm y
  have hxP (i : Fin k) : x i ∣ P := by
    change x i ∣ ∏ j ∈ Finset.range k, (t+j)
    rw [←hl]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  have yL (i : Fin k) : y i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
  have xL : P ∣ L := by
    change (∏ j ∈ Finset.range k, (t+j)) ∣ L
    rw [←hl]
    exact Finset.lcm_dvd (fun i _ => (dvd_mul_right (x i) (g i)).trans (yL i))
  have gL : (∏ i, g i) ∣ L :=
    prod_dvd_common g _ cp (fun i _ => (dvd_mul_left (g i) (x i)).trans (yL i))
  have final : L = P*(∏ i, g i) := by
    apply Nat.dvd_antisymm
    · exact Finset.lcm_dvd (fun i hi => Nat.mul_dvd_mul (hxP i) (Finset.dvd_prod_of_mem g hi))
    · exact (Nat.coprime_prod_right_iff.mpr (fun i _ => cpP i)).mul_dvd_of_dvd_of_dvd xL gL
  refine ⟨y, fun i => Nat.mul_pos (hx i) (by dsimp [g]; omega), ?_, t+M*q, by omega, ?_⟩
  · simp only [y,g,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Finset.sum_add_distrib,
      ←Finset.sum_mul,hs,c,P]
  · change L = _
    rw [final, ←Fin.prod_univ_eq_prod_range (fun j => t+M*q+j) k]
    change (∏ j ∈ Finset.range k,(t+j)) * _ = _
    rw [←Fin.prod_univ_eq_prod_range (fun j => t+j) k,←Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => shifted i)

end OMA.A392684

namespace OMA.A392684

/-- For positive witnesses the common difference is strictly positive. -/
theorem stride_positive {k t : ℕ} (hk : 0<k) (ht : 0<t)
    {x : Fin k → ℕ} (hx : ∀ i, 0<x i) :
    0 < ∑ i, x i * (k.factorial*(∏ j ∈ Finset.range k, (t+j))*
      ((∏ j ∈ Finset.range k, (t+j))/(t+i.val))) := by
  let P := ∏ j ∈ Finset.range k, (t+j)
  have hp : 0<P := Finset.prod_pos (fun j _ => by omega)
  let i : Fin k := ⟨0,hk⟩
  have hd : t+i.val ∣ P := Finset.dvd_prod_of_mem (fun j => t+j) (Finset.mem_range.mpr i.isLt)
  have hd' : 0<P/(t+i.val) := Nat.div_pos (Nat.le_of_dvd hp hd) (by omega)
  exact lt_of_lt_of_le (Nat.mul_pos (hx i) (Nat.mul_pos (Nat.mul_pos k.factorial_pos hp) hd'))
    (Finset.single_le_sum (f:=fun i : Fin k => x i*(k.factorial*P*(P/(t+i.val))))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

end OMA.A392684

namespace OMA.A392684

/-- Check a batch of four endpoint witnesses with block starting at one.
Unlisted entries of each tuple are one. -/
private theorem boundary_batch {k a : ℕ} (lo : a≤k) (hi : k<a+4)
    (seeds : List (List ℕ))
    (check : let x (j : Fin 4) (i : Fin (a+j.val)) :=
       ((seeds[j.val]?.getD [])[i.val]?).getD 1
     ∀ j : Fin 4, (∀ i, 0 < x j i) ∧ ∑ i, x j i = 2^(a+j.val)-2 ∧
       Finset.univ.lcm (x j) = ∏ t ∈ Finset.range (a+j.val), (1+t)) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  let j : Fin 4 := ⟨k-a, by omega⟩
  let x (i : Fin (a+j.val)) := ((seeds[j.val]?.getD [])[i.val]?).getD 1
  have h := check j
  have rep : (∃ y : Fin (a+j.val) → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^(a+j.val)-2) ∧
      ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range (a+j.val), (s+j)) :=
    ⟨x, h.1, h.2.1, 1, by decide, h.2.2⟩
  exact (congrArg (fun b : ℕ => ∃ y : Fin b → ℕ, (∀ i, 0<y i) ∧
    ∑ i, y i = 2^b-2 ∧ ∃ s : ℕ, 0<s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range b, (s+j))
    (show a+j.val=k by dsimp [j]; omega)).mp rep

set_option maxRecDepth 10000 in
private theorem boundary_5 {k : ℕ} (lo : 5≤k) (hi : k≤8) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [8, 3, 5, 12, 2],
    [16, 9, 5, 30],
    [16, 9, 5, 7, 84, 4],
    [128, 9, 5, 7, 96, 7]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_9 {k : ℕ} (lo : 9≤k) (hi : k≤12) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [128, 81, 5, 7, 280, 6],
    [256, 81, 25, 7, 648],
    [256, 81, 25, 7, 11, 1650, 12],
    [1024, 243, 25, 7, 11, 2772, 7]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_13 {k : ℕ} (lo : 13≤k) (hi : k≤16) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [1024, 243, 25, 7, 11, 13, 6825, 36, 2],
    [2048, 243, 25, 49, 11, 13, 13860, 126, 2],
    [2048, 729, 125, 49, 11, 13, 27648, 2048, 81, 9],
    [32768, 729, 125, 49, 11, 13, 31104, 648, 72, 9]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_17 {k : ℕ} (lo : 17≤k) (hi : k≤20) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [32768, 729, 125, 49, 11, 13, 17, 93312, 3888, 144, 8],
    [65536, 6561, 125, 49, 11, 13, 17, 186624, 3072, 108, 18, 2],
    [65536, 6561, 125, 49, 11, 13, 17, 19, 442368, 9216, 324, 36, 4, 2],
    [262144, 6561, 625, 49, 11, 13, 17, 19, 746496, 31104, 1458, 64, 6]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_21 {k : ℕ} (lo : 21≤k) (hi : k≤24) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [262144, 19683, 625, 343, 11, 13, 17, 19, 1769472, 41472, 3072, 256, 12, 4],
    [524288, 19683, 625, 343, 121, 13, 17, 19, 3538944, 104976, 5184, 72, 8],
    [524288, 19683, 625, 343, 121, 13, 17, 19, 23, 7077888, 746496, 18432, 648],
    [4194304, 59049, 625, 343, 121, 13, 17, 19, 23, 11943936, 559872, 18432, 432, 18]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_25 {k : ℕ} (lo : 25≤k) (hi : k≤28) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [4194304, 59049, 15625, 343, 121, 13, 17, 19, 23, 28311552, 944784, 27648, 864, 54, 4],
    [8388608, 59049, 15625, 343, 121, 169, 17, 19, 23, 56623104, 1990656, 31104, 9, 3],
    [8388608, 1594323, 15625, 343, 121, 169, 17, 19, 23, 120932352, 3188646, 93312, 4096, 54, 6],
    [33554432, 1594323, 15625, 2401, 121, 169, 17, 19, 23, 226492416, 6718464, 55296, 2048, 81, 6]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_29 {k : ℕ} (lo : 29≤k) (hi : k≤32) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [33554432, 1594323, 15625, 2401, 121, 169, 17, 19, 23, 29, 483729408, 17915904, 55296, 3072, 54, 4],
    [67108864, 4782969, 78125, 2401, 121, 169, 17, 19, 23, 29, 967458816, 34012224, 294912, 3072, 36, 9, 3],
    [67108864, 4782969, 78125, 2401, 121, 169, 17, 19, 23, 29, 31, 2038431744, 35831808, 1179648, 65536, 2048, 72, 9],
    [2147483648, 4782969, 78125, 2401, 121, 169, 17, 19, 23, 29, 31, 2038431744, 102036672, 2125764, 24576, 864, 96, 12]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_33 {k : ℕ} (lo : 33≤k) (hi : k≤36) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [2147483648, 14348907, 78125, 2401, 1331, 169, 17, 19, 23, 29, 31, 6115295232, 306110016, 6377292, 236196, 1024, 108, 6, 2],
    [4294967296, 14348907, 78125, 2401, 1331, 169, 289, 19, 23, 29, 31, 12230590464, 612220032, 26873856, 746496, 39366, 324, 8],
    [4294967296, 14348907, 390625, 16807, 1331, 169, 289, 19, 23, 29, 31, 29386561536, 644972544, 17915904, 559872, 2916, 48, 3],
    [17179869184, 129140163, 390625, 16807, 1331, 169, 289, 19, 23, 29, 31, 48922361856, 2448880128, 38263752, 531441, 20736, 128, 4, 2]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_37 {k : ℕ} (lo : 37≤k) (hi : k≤40) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [17179869184, 129140163, 390625, 16807, 1331, 169, 289, 19, 23, 29, 31, 37, 117546246144, 2579890176, 3359232, 36864, 2304, 24],
    [34359738368, 129140163, 390625, 16807, 1331, 169, 289, 361, 23, 29, 31, 37, 235092492288, 5159780352, 136048896, 294912, 2187, 54],
    [34359738368, 387420489, 390625, 16807, 1331, 2197, 289, 361, 23, 29, 31, 37, 495338913792, 19591041024, 76527504, 1679616, 78732, 2592, 18, 2],
    [274877906944, 387420489, 1953125, 16807, 1331, 2197, 289, 361, 23, 29, 31, 37, 793437161472, 29386561536, 1377495072, 43046721, 59049, 2187, 48, 6]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_41 {k : ℕ} (lo : 41≤k) (hi : k≤44) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [274877906944, 387420489, 1953125, 16807, 1331, 2197, 289, 361, 23, 29, 31, 37, 41, 1880739938304, 41278242816, 1719926784, 17006112, 786432, 52488, 864, 24, 3],
    [549755813888, 1162261467, 1953125, 117649, 1331, 2197, 289, 361, 23, 29, 31, 37, 41, 3761479876608, 82556485632, 3057647616, 31850496, 497664, 2592, 4],
    [549755813888, 1162261467, 1953125, 117649, 1331, 2197, 289, 361, 23, 29, 31, 37, 41, 43, 7925422620672, 313456656384, 6198727824, 90699264, 3981312, 177147, 8748, 288, 36],
    [2199023255552, 1162261467, 1953125, 117649, 14641, 2197, 289, 361, 23, 29, 31, 37, 41, 43, 15045919506432, 330225942528, 15479341056, 362797056, 10616832, 221184, 13122, 648, 48, 3]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_45 {k : ℕ} (lo : 45≤k) (hi : k≤48) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [2199023255552, 10460353203, 9765625, 117649, 14641, 2197, 289, 361, 23, 29, 31, 37, 41, 43, 31701690482688, 1253826625536, 19327352832, 34012224, 104976, 768, 54, 8],
    [4398046511104, 10460353203, 9765625, 117649, 14641, 2197, 289, 361, 529, 29, 31, 37, 41, 43, 63403380965376, 2507653251072, 48922361856, 268435456, 2359296, 36864, 1728, 192, 18, 3],
    [4398046511104, 10460353203, 9765625, 117649, 14641, 2197, 289, 361, 529, 29, 31, 37, 41, 43, 47, 135413275557888, 892616806656, 22039921152, 1033121304, 5971968, 209952, 512, 36, 9],
    [70368744177664, 31381059609, 9765625, 117649, 14641, 2197, 289, 361, 529, 29, 31, 37, 41, 43, 47, 203119913336832, 7925422620672, 29386561536, 114791256, 4251528, 9216, 768, 27, 3]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_49 {k : ℕ} (lo : 49≤k) (hi : k≤52) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [70368744177664, 31381059609, 9765625, 5764801, 14641, 2197, 289, 361, 529, 29, 31, 37, 41, 43, 47, 481469424205824, 10711401679872, 352638738432, 16307453952, 40310784, 236196, 9216, 1024, 36, 6],
    [140737488355328, 31381059609, 244140625, 5764801, 14641, 2197, 289, 361, 529, 29, 31, 37, 41, 43, 47, 962938848411648, 21422803359744, 743008370688, 26121388032, 5971968, 1728, 162, 16, 2],
    [140737488355328, 94143178827, 244140625, 5764801, 14641, 2197, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 2056589122535424, 53496602689536, 880602513408, 1549681956, 53747712, 1048576, 6144, 12],
    [562949953421312, 94143178827, 244140625, 5764801, 14641, 28561, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 3851755393646592, 85691213438976, 3012581722464, 94143178827, 1934917632, 13436928, 472392, 1728, 128, 2]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_53 {k : ℕ} (lo : 53≤k) (hi : k≤56) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [562949953421312, 94143178827, 244140625, 5764801, 14641, 28561, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 53, 8226356490141696, 213986410758144, 3761479876608, 49589822592, 918330048, 19131876, 124416, 729, 2],
    [1125899906842624, 2541865828329, 244140625, 5764801, 14641, 28561, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 53, 16452712980283392, 427972821516288, 5083731656658, 185752092672, 1162261467, 38263752, 746496, 34992, 512, 54, 6, 2],
    [1125899906842624, 2541865828329, 1220703125, 5764801, 161051, 28561, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 53, 34665798542819328, 228509902503936, 6025163444928, 19591041024, 816293376, 3359232, 165888, 1536, 108, 6],
    [9007199254740992, 2541865828329, 1220703125, 40353607, 161051, 28561, 4913, 361, 529, 29, 31, 37, 41, 43, 47, 53, 61628086298345472, 1371059415023616, 48201307559424, 502096953744, 2448880128, 86093442, 3188646, 59049, 2592, 36, 6, 2]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_57 {k : ℕ} (lo : 57≤k) (hi : k≤60) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [9007199254740992, 7625597484987, 1220703125, 40353607, 161051, 28561, 4913, 6859, 529, 29, 31, 37, 41, 43, 47, 53, 131621703842267136, 3470494144278528, 8033551259904, 125524238436, 4897760256, 2519424, 46656, 576, 16, 2],
    [18014398509481984, 7625597484987, 1220703125, 40353607, 161051, 28561, 4913, 6859, 529, 841, 31, 37, 41, 43, 47, 53, 263243407684534272, 6940988288557056, 23776267862016, 176319369216, 2176782336, 45349632, 995328, 34992, 144, 9],
    [18014398509481984, 7625597484987, 1220703125, 40353607, 161051, 28561, 4913, 6859, 529, 841, 31, 37, 41, 43, 47, 53, 59, 554652776685109248, 3656158440062976, 128536820158464, 1253826625536, 1162261467, 944784, 32768, 1296, 144, 3],
    [72057594037927936, 22876792454961, 6103515625, 40353607, 161051, 28561, 4913, 6859, 529, 841, 31, 37, 41, 43, 47, 53, 59, 1052973630738137088, 27763953154228224, 101559956668416, 1880739938304, 2902376448, 136048896, 4782969, 209952, 1296, 144, 9, 3]] (by decide)

set_option maxRecDepth 10000 in
private theorem boundary_61 {k : ℕ} (lo : 61≤k) (hi : k≤64) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) :=
  boundary_batch lo (by omega) [
    [72057594037927936, 22876792454961, 6103515625, 40353607, 161051, 28561, 4913, 6859, 529, 841, 31, 37, 41, 43, 47, 53, 59, 61, 2218611106740436992, 14624633760251904, 514147280633856, 12524124635136, 117546246144, 2754990144, 31850496, 186624, 6912, 432, 18, 6],
    [144115188075855872, 22876792454961, 6103515625, 40353607, 161051, 28561, 4913, 6859, 529, 841, 961, 37, 41, 43, 47, 53, 59, 61, 4437222213480873984, 29249267520503808, 1068725302198272, 7625597484987, 111577100832, 3869835264, 63700992, 3188646, 110592, 6144, 216, 12],
    [144115188075855872, 205891132094649, 6103515625, 282475249, 161051, 28561, 4913, 6859, 529, 841, 961, 37, 41, 43, 47, 53, 59, 61, 8995520821969944576, 83291859462684672, 237494511599616, 753145430616, 22039921152, 129140163, 1889568, 19683, 256, 18],
    [9223372036854775808, 205891132094649, 6103515625, 282475249, 161051, 28561, 4913, 6859, 529, 841, 961, 37, 41, 43, 47, 53, 59, 61, 8995520821969944576, 222111625233825792, 5484237660094464, 48201307559424, 1236950581248, 15479341056, 725594112, 9437184, 104976, 3072, 288]] (by decide)

/-- At the lower endpoint for five to sixty-four summands, the consecutive product
can always be taken to be the factorial. Trailing ones are implicit in each table. -/
theorem boundary_to_64 {k : ℕ} (lo : 5 ≤ k) (hi : k ≤ 64) :
    (∃ y : Fin k → ℕ, (∀ i, 0 < y i) ∧ ∑ i, y i = (2^k-2) ∧
        ∃ s : ℕ, 0 < s ∧ Finset.univ.lcm y = ∏ j ∈ Finset.range k, (s+j)) := by
  by_cases h5 : k≤8
  · exact boundary_5 (by omega) h5
  by_cases h9 : k≤12
  · exact boundary_9 (by omega) h9
  by_cases h13 : k≤16
  · exact boundary_13 (by omega) h13
  by_cases h17 : k≤20
  · exact boundary_17 (by omega) h17
  by_cases h21 : k≤24
  · exact boundary_21 (by omega) h21
  by_cases h25 : k≤28
  · exact boundary_25 (by omega) h25
  by_cases h29 : k≤32
  · exact boundary_29 (by omega) h29
  by_cases h33 : k≤36
  · exact boundary_33 (by omega) h33
  by_cases h37 : k≤40
  · exact boundary_37 (by omega) h37
  by_cases h41 : k≤44
  · exact boundary_41 (by omega) h41
  by_cases h45 : k≤48
  · exact boundary_45 (by omega) h45
  by_cases h49 : k≤52
  · exact boundary_49 (by omega) h49
  by_cases h53 : k≤56
  · exact boundary_53 (by omega) h53
  by_cases h57 : k≤60
  · exact boundary_57 (by omega) h57
  exact boundary_61 (by omega) hi

end OMA.A392684

namespace OMA.R_oeis_a392684_R1

/-- The first admissible total, above the verified finite range of summand counts. -/
def H1 : Prop := ∀ k : ℕ, 65 ≤ k →
  ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = 2^k-2 ∧
    ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j)

/-- An interior total requires a fresh witness only if every arithmetic progression
generated by a smaller admissible witness misses it. -/
def H2 : Prop := ∀ k : ℕ, 5 ≤ k → ∀ n : ℕ, 2^k-2 < n →
  (¬ ∃ (t q : ℕ) (x : Fin k → ℕ), 0<t ∧ 0<q ∧ (∀ i, 0<x i) ∧
    2^k-2 ≤ ∑ i, x i ∧ (∑ i, x i) < n ∧
    Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j) ∧
    (let P := ∏ j ∈ Finset.range k, (t+j)
     n = (∑ i, x i) + (∑ i, x i * (k.factorial*P*(P/(t+i.val))))*q)) →
  ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
    ∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t+j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392684.main := by
  intro h₁ h₂ k hk n hn
  by_cases h3 : k=3
  · subst k
    exact A392684.representation_three (by simpa using hn)
  by_cases h4 : k=4
  · subst k
    exact A392684.representation_four (by simpa using hn)
  by_cases hboundary : n=2^k-2
  · subst n
    by_cases hsmall : k≤64
    · exact A392684.boundary_to_64 (by omega) hsmall
    · exact h₁ k (by omega)
  classical
  by_contra miss
  apply miss (h₂ k (by omega) n (by omega) ?_)
  rintro ⟨t, q, x, ht, _, hx, _, _, hl, eq⟩
  apply miss
  rw [eq]
  exact A392684.lift_representation hx rfl ht hl q

/-- Every full solution implies both residual statements. -/
theorem necessary (h : type_of% @OMA.S_oeis_a392684.main) : H1 ∧ H2 := by
  exact ⟨fun k hk => h k (by omega) _ le_rfl,
    fun k hk n hn _ => h k (by omega) n hn.le⟩

end OMA.R_oeis_a392684_R1
