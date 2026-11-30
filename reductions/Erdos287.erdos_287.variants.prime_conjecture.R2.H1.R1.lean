import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R2
import Mathlib

/-!
A finite lower-bound sieve for the shifted primes 2*q-1 in the dyadic band.
The moduli have level (2*N)^(49/100) and the sifting limit is (2*N)^(1/6).
The model uses the actual number of primes in the band.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H1_R1

/-- A dimension-one lower sieve weight for odd integers and its model mass. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    let P := (Finset.Icc ((N+2)/2) N).filter Nat.Prime
    let D := (Finset.Icc 1 (2*N)).filter (fun d : ℕ => Odd d ∧ d^100 ≤ (2*N)^49)
    ∃ w : ℕ → ℝ, (∀ d ∈ D, |w d| ≤ 1) ∧
      (∀ m : ℕ, m % 2 = 1 →
        (∑ d ∈ D, if d ∣ m then w d else 0) ≤
          if ∀ r : ℕ, r.Prime → r^6 ≤ 2*N → ¬ r ∣ m then (1:ℝ) else 0) ∧
      (7:ℝ)/4 * N / (Real.log N)^2 ≤
        ∑ d ∈ D, w d * ((P.card : ℝ) / (d.totient : ℝ))

/-- A mean discrepancy bound at the two endpoints, uniform over reduced residue classes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    let U := (Finset.Icc 1 N).filter Nat.Prime
    let L := (Finset.Icc 1 (N/2)).filter Nat.Prime
    let D := (Finset.Icc 1 (2*N)).filter (fun d : ℕ => Odd d ∧ d^100 ≤ (2*N)^49)
    let E (T : Finset ℕ) (d a : ℕ) : ℝ :=
      |((T.filter (fun q => Nat.ModEq d q a)).card : ℝ) - (T.card : ℝ) / (d.totient : ℝ)|
    ∀ a : ℕ → ℕ, (∀ d ∈ D, Nat.Coprime (a d) d) →
      (∑ d ∈ D, (E U d (a d) + E L d (a d))) ≤ (1:ℝ)/20 * N / (Real.log N)^2

/-- Passing from prefix counts to a disjoint band costs just the two endpoint errors. -/
lemma band_error (L P : Finset ℕ) (hd : Disjoint L P) (c : ℕ → Prop)
    [DecidablePred c] (f : ℝ) :
    |((P.filter c).card : ℝ) - (P.card : ℝ)/f| ≤
    |(((L ∪ P).filter c).card : ℝ) - ((L ∪ P).card : ℝ)/f| +
      |((L.filter c).card : ℝ) - (L.card : ℝ)/f| := by
  have hs : Disjoint (L.filter c) (P.filter c) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.filter_union, Finset.card_union_of_disjoint hs, Finset.card_union_of_disjoint hd]
  push_cast
  have aux (a b x y : ℝ) :
      |b-y/f| ≤ |(a+b)-(x+y)/f| + |a-x/f| := by
    calc
      _ = |((a+b)-(x+y)/f)-(a-x/f)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  exact aux _ _ _ _

lemma inverse_two_class {d q : ℕ} (hd : Odd d) (hq : 0 < q) :
    d ∣ 2*q-1 ↔ Nat.ModEq d q ((d+1)/2) := by
  let a := (d+1)/2
  have ha : 2*a = d+1 := by obtain ⟨k,hk⟩ := hd; dsimp [a]; omega
  have hu : Nat.ModEq d (2*a) 1 := by
    rw [ha]
    change (d+1)%d = 1%d
    simp
  change d ∣ 2*q-1 ↔ Nat.ModEq d q a
  rw [← Nat.modEq_iff_dvd' (by omega : 1 ≤ 2*q)]
  constructor
  · intro h
    have hx : Nat.ModEq d ((2*a)*q) a := by
      simpa [mul_left_comm, mul_assoc, mul_comm] using h.symm.mul_left a
    have hy : Nat.ModEq d ((2*a)*q) q := by simpa using hu.mul_right q
    exact hy.symm.trans hx
  · intro h
    exact ((h.mul_left 2).trans hu).symm

/-- The selected class is reduced, including when the modulus is one. -/
lemma inverse_two_coprime {d : ℕ} (hd : Odd d) : Nat.Coprime ((d+1)/2) d := by
  let a := (d+1)/2
  have ha : 2*a = d+1 := by obtain ⟨k,hk⟩ := hd; dsimp [a]; omega
  change a.gcd d = 1
  have hm : a.gcd d ∣ 2*a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a d) 2
  have h := Nat.dvd_sub hm (Nat.gcd_dvd_right a d)
  rwa [show 2*a-d = 1 by omega, Nat.dvd_one] at h

/-- Finite dual inequality for any divisibility sequence and any bounded lower weight. -/
lemma finite_minorant (P D : Finset ℕ) (m : ℕ → ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] (w g : ℕ → ℝ) (hw : ∀ d ∈ D, |w d| ≤ 1)
    (hm : ∀ q ∈ P, (∑ d ∈ D, if d ∣ m q then w d else 0) ≤
      if keep q then (1:ℝ) else 0) :
    (∑ d ∈ D, w d * g d) -
      (∑ d ∈ D, |((P.filter (fun q => d ∣ m q)).card : ℝ) - g d|) ≤
      ((P.filter keep).card : ℝ) := by
  classical
  let A (d : ℕ) : ℝ := ((P.filter (fun q => d ∣ m q)).card : ℝ)
  have hf (d : ℕ) : (∑ q ∈ P, if d ∣ m q then w d else 0) = w d * A d := by
    rw [← Finset.sum_filter]
    simp [A, mul_comm]
  have hsum : (∑ d ∈ D, w d * A d) ≤ ((P.filter keep).card : ℝ) := by
    calc
      _ = ∑ d ∈ D, ∑ q ∈ P, if d ∣ m q then w d else 0 :=
        Finset.sum_congr rfl fun d _ => (hf d).symm
      _ = ∑ q ∈ P, ∑ d ∈ D, if d ∣ m q then w d else 0 := Finset.sum_comm
      _ ≤ ∑ q ∈ P, if keep q then (1:ℝ) else 0 := Finset.sum_le_sum hm
      _ = _ := by rw [← Finset.sum_filter]; simp
  apply le_trans ?_ hsum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro d hd
  change w d * g d - |A d-g d| ≤ w d * A d
  have hab : |w d * (A d-g d)| ≤ |A d-g d| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (hw d hd) (abs_nonneg (A d-g d))
  have hneg := neg_abs_le (w d * (A d-g d))
  nlinarith only [hab,hneg]

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2.H1 := by
  classical
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max B C, fun N hN => ?_⟩
  let P := (Finset.Icc ((N+2)/2) N).filter Nat.Prime
  let D := (Finset.Icc 1 (2*N)).filter (fun d : ℕ => Odd d ∧ d^100 ≤ (2*N)^49)
  let keep := fun q : ℕ => ∀ r : ℕ, r.Prime → r^6 ≤ 2*N → ¬ r ∣ 2*q-1
  let g := fun d : ℕ => (P.card : ℝ) / (d.totient : ℝ)
  obtain ⟨w,hw,hm,hmain⟩ := hB N ((le_max_left B C).trans hN)
  let L := (Finset.Icc 1 (N/2)).filter Nat.Prime
  let U := (Finset.Icc 1 N).filter Nat.Prime
  let a := fun d : ℕ => (d+1)/2
  let E := fun (T : Finset ℕ) (d : ℕ) =>
    |((T.filter (fun q => Nat.ModEq d q (a d))).card : ℝ) - (T.card : ℝ)/(d.totient : ℝ)|
  have hu : U = L ∪ P := by
    ext q
    by_cases hq : q.Prime <;> simp [U,L,P,Finset.mem_Icc,hq]
    omega
  have hdLP : Disjoint L P := by
    rw [Finset.disjoint_left]
    intro q hl hp
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).2
    have hge := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    omega
  have hends := hC N ((le_max_right B C).trans hN) a
    (fun d hd => inverse_two_coprime (Finset.mem_filter.mp hd).2.1)
  change (∑ d ∈ D, (E U d + E L d)) ≤ (1:ℝ)/20 * N / (Real.log N)^2 at hends
  have hband : (∑ d ∈ D, E P d) ≤ ∑ d ∈ D, (E U d + E L d) := by
    apply Finset.sum_le_sum
    intro d _
    rw [hu]
    exact band_error L P hdLP _ _
  have herr := hband.trans hends
  change (7:ℝ)/4 * N / (Real.log N)^2 ≤ ∑ d ∈ D, w d * g d at hmain
  change (∑ d ∈ D, |((P.filter (fun q => Nat.ModEq d q ((d+1)/2))).card : ℝ)-g d|)
    ≤ (1:ℝ)/20 * N / (Real.log N)^2 at herr
  have hpos (q : ℕ) (hq : q ∈ P) : 0 < q := (Finset.mem_filter.mp hq).2.pos
  have hminor (q : ℕ) (hq : q ∈ P) := hm (2*q-1) (by have := hpos q hq; omega)
  have hf := finite_minorant P D (fun q => 2*q-1) keep w g hw hminor
  have heq (d : ℕ) (hd : d ∈ D) :
      P.filter (fun q => d ∣ 2*q-1) = P.filter (fun q => Nat.ModEq d q ((d+1)/2)) :=
    Finset.filter_congr fun q hq => inverse_two_class (Finset.mem_filter.mp hd).2.1 (hpos q hq)
  have he : (∑ d ∈ D, |((P.filter (fun q => d ∣ 2*q-1)).card : ℝ)-g d|) =
    ∑ d ∈ D, |((P.filter (fun q => Nat.ModEq d q ((d+1)/2))).card : ℝ)-g d| :=
    Finset.sum_congr rfl fun d hd => by rw [heq d hd]
  rw [he] at hf
  have hcount : (17:ℝ)/10 * N / (Real.log N)^2 ≤ ((P.filter keep).card : ℝ) := by
    calc
      _ = (7:ℝ)/4 * N / (Real.log N)^2 - (1:ℝ)/20 * N / (Real.log N)^2 := by ring
      _ ≤ _ := (sub_le_sub hmain herr).trans hf
  simpa only [P, keep, Finset.filter_filter] using hcount

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R2_H1_R1
