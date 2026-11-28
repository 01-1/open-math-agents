import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

-- uses note #223549
-- Attribution also documented in parent notes #211448, #212287, #223054.

/-! The no-11 child of the exponent-13 reduction is empty.
The normalized chain budget and dyadic tail bound give a ratio at most
1998728997099 / 10^12, strictly below two, whenever 11 is absent.
The saturated balance comes from the merged parent reduction (PR 41677).
This proof is the no-11 portion of @masonhargrave's desk notes 211448 and 212287.
@wkblack independently obtained an exhaustive numerical bound in note 207351.
@physbuzz reported a parallel certificate in note 219517. -/
-- Extends the minimum-vertex induction in the Left to Solve path_bound lemma
-- for Erdős 1052 (reduction by @adammcarter) to allocation of additive costs.
namespace OMA.ChainBudget

open Finset

/-- On finite disjoint decreasing paths, charge every vertex to its terminal vertex.
The allocated costs sum exactly to the total cost, and each terminal weight bounds
its path product at the allocated cost. -/
theorem path_bound_with_leaf_cost (g cost : ℕ → ℕ) (atom : ℕ → ℚ) (w : ℕ → ℕ → ℚ)
    (P : Finset ℕ)
    (decreasing : ∀ p ∈ P, g p ∈ P → g p < p)
    (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r)
    (atom_nonneg : ∀ p ∈ P, 0 ≤ atom p)
    (weight_nonneg : ∀ p ∈ P, ∀ b, 0 ≤ w p b)
    (single : ∀ p ∈ P, atom p ≤ w p (cost p))
    (step : ∀ p ∈ P, g p ∈ P → ∀ b, atom (g p) * w p b ≤ w (g p) (cost (g p) + b)) :
    ∃ b : ℕ → ℕ,
      (∑ q ∈ P.filter (fun q => g q ∉ P), b q) = ∑ p ∈ P, cost p ∧
      (∀ q ∈ P.filter (fun x => g x ∉ P), cost q ≤ b q) ∧
      (∏ p ∈ P, atom p) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), w q (b q) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases empty : P = ∅
    · subst P
      exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    obtain ⟨q, hq, hmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' (Finset.nonempty_iff_ne_empty.mpr empty),
       P.min'_mem _, fun p hp => P.min'_le p hp⟩
    have gq : g q ∉ P := fun h => (not_lt_of_ge (hmin _ h)) (decreasing q hq h)
    let A := P.erase q
    let L := P.filter (fun p => g p ∉ P)
    let R := L.erase q
    have sub : A ⊆ P := Finset.erase_subset _ _
    have hqL : q ∈ L := Finset.mem_filter.mpr ⟨hq, gq⟩
    have hRL : R ⊆ L := Finset.erase_subset _ _
    have hLP : L ⊆ P := Finset.filter_subset _ _
    obtain ⟨b,hcost,hown,hmass⟩ := ih A (Finset.erase_ssubset hq)
      (fun p hp hg => decreasing p (sub hp) (sub hg))
      (fun p hp r hr hg he => unique p (sub hp) r (sub hr) (sub hg) he)
      (fun p hp => atom_nonneg p (sub hp)) (fun p hp => weight_nonneg p (sub hp))
      (fun p hp => single p (sub hp)) (fun p hp hg => step p (sub hp) (sub hg))
    have rest_nonneg : 0 ≤ ∏ x ∈ R, w x (b x) :=
      Finset.prod_nonneg fun x hx => weight_nonneg x (hLP (hRL hx)) _
    have retained {x : ℕ} (hx : x ∈ R) : x ∈ A.filter (fun y => g y ∉ A) := by
      have h := Finset.mem_filter.mp (hRL hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,h.1⟩,
        fun hg => h.2 (sub hg)⟩
    have transfer (d : ℕ) (hd : cost q ≤ d)
        (sum_eq : d + ∑ x ∈ R, b x = cost q + ∑ x ∈ A, cost x)
        (prod_le : atom q * (∏ x ∈ A.filter (fun x => g x ∉ A), w x (b x)) ≤
          w q d * ∏ x ∈ R, w x (b x)) :
        ∃ b : ℕ → ℕ, (∑ x ∈ L, b x) = ∑ x ∈ P, cost x ∧
          (∀ x ∈ L, cost x ≤ b x) ∧
          (∏ x ∈ P, atom x) ≤ ∏ x ∈ L, w x (b x) := by
      let b' (x : ℕ) := if x = q then d else b x
      have hq' : b' q = d := by simp [b']
      have hr' (x : ℕ) (hx : x ∈ R) : b' x = b x :=
        if_neg (Finset.ne_of_mem_erase hx)
      refine ⟨b', ?_, ?_, ?_⟩
      · rw [← Finset.add_sum_erase L b' hqL, ← Finset.add_sum_erase P cost hq, hq']
        exact (congrArg (d + ·) (Finset.sum_congr rfl hr')).trans sum_eq
      · intro x hx
        by_cases e : x = q
        · subst x; simpa only [hq'] using hd
        · have hxR : x ∈ R := Finset.mem_erase.mpr ⟨e,hx⟩
          rw [hr' x hxR]
          exact hown x (retained hxR)
      · rw [← Finset.mul_prod_erase L (fun x => w x (b' x)) hqL,
            ← Finset.mul_prod_erase P atom hq, hq']
        have hrw : (∏ x ∈ R, w x (b' x)) = ∏ x ∈ R, w x (b x) :=
          Finset.prod_congr rfl fun x hx => congrArg (w x) (hr' x hx)
        rw [show L.erase q = R from rfl, hrw]
        exact (mul_le_mul_of_nonneg_left hmass (atom_nonneg q hq)).trans prod_le
    by_cases parent : ∃ p ∈ P, g p = q
    · obtain ⟨p, hp, hpq⟩ := parent
      have hqp : q < p := hpq ▸ decreasing p hp (hpq ▸ hq)
      have hpR : p ∉ R := fun h =>
        (Finset.mem_filter.mp (hRL h)).2 (hpq ▸ hq)
      have leaves : A.filter (fun x => g x ∉ A) = insert p R := by
        ext x
        simp only [A, R, L, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
        constructor
        · rintro ⟨⟨hxq,hxP⟩,hx⟩
          by_cases e : g x = q
          · exact Or.inl ((unique p hp x hxP (hpq ▸ hq) (hpq.trans e.symm)).symm)
          · exact Or.inr ⟨hxq,hxP,fun h => hx e h⟩
        · rintro (rfl | ⟨hxq,hxP,hx⟩)
          · exact ⟨⟨ne_of_gt hqp,hp⟩,fun h => absurd hpq h⟩
          · exact ⟨⟨hxq,hxP⟩,fun _ h => hx h⟩
      rw [leaves, Finset.sum_insert hpR] at hcost
      apply transfer (cost q + b p) (Nat.le_add_right _ _)
      · simp only [Nat.add_assoc, hcost]
      · rw [leaves, Finset.prod_insert hpR, ← mul_assoc]
        have bound := step p hp (hpq ▸ hq) (b p)
        rw [hpq] at bound
        exact mul_le_mul_of_nonneg_right bound rest_nonneg
    · have leaves : A.filter (fun x => g x ∉ A) = R := by
        ext x
        simp only [A, R, L, Finset.mem_filter, Finset.mem_erase, not_and]
        constructor
        · rintro ⟨⟨hxq,hxP⟩,hx⟩
          exact ⟨hxq,hxP,fun h => hx (fun e => parent ⟨x,hxP,e⟩) h⟩
        · rintro ⟨hxq,hxP,hx⟩
          exact ⟨⟨hxq,hxP⟩, fun _ h => hx h⟩
      rw [leaves] at hcost
      apply transfer (cost q) le_rfl
      · rw [hcost]
      · rw [leaves]
        exact mul_le_mul_of_nonneg_right (single q hq) rest_nonneg

theorem path_bound_with_cost (g cost : ℕ → ℕ) (atom : ℕ → ℚ) (w : ℕ → ℕ → ℚ)
    (P : Finset ℕ)
    (decreasing : ∀ p ∈ P, g p ∈ P → g p < p)
    (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r)
    (atom_nonneg : ∀ p ∈ P, 0 ≤ atom p)
    (weight_nonneg : ∀ p ∈ P, ∀ b, 0 ≤ w p b)
    (single : ∀ p ∈ P, atom p ≤ w p (cost p))
    (step : ∀ p ∈ P, g p ∈ P → ∀ b, atom (g p) * w p b ≤ w (g p) (cost (g p) + b)) :
    ∃ b : ℕ → ℕ,
      (∑ q ∈ P.filter (fun q => g q ∉ P), b q) = ∑ p ∈ P, cost p ∧
      (∏ p ∈ P, atom p) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), w q (b q) := by
  obtain ⟨b,hs,_,hp⟩ := path_bound_with_leaf_cost g cost atom w P decreasing unique
    atom_nonneg weight_nonneg single step
  exact ⟨b,hs,hp⟩

end OMA.ChainBudget

namespace OMA.ChainCertificate

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one exists_child facts prime_dvd_prime_pow two_pow_mul_pow_of_odd_primes_eq)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem eleven_dvd_of_exponent_thirteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13) :
    11 ∣ n := by
  let bestLevel (raw : ℕ → ℕ → ℕ → ℚ) (n p b : ℕ) : ℚ :=
    Nat.rec (raw 0 p b) (fun k prev => min prev (raw (k+1) p b)) n

  have bestLevel_le (raw : ℕ → ℕ → ℕ → ℚ) (k p b : ℕ) :
      bestLevel raw k p b ≤ raw k p b := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _

  have le_bestLevel (raw : ℕ → ℕ → ℕ → ℚ) {x : ℚ} {p b : ℕ}
      (h : ∀ k, x ≤ raw k p b) (k : ℕ) : x ≤ bestLevel raw k p b := by
    induction k with
    | zero => exact h 0
    | succ k ih => exact le_min ih (h _)

  have bestLevel_step (raw : ℕ → ℕ → ℕ → ℚ) {x : ℚ} (hx : 0 ≤ x)
      {p c b d : ℕ} (base : x * raw 0 p b ≤ raw 0 c d)
      (step : ∀ k, x * raw k p b ≤ raw (k+1) c d) (k : ℕ) :
      x * bestLevel raw k p b ≤ bestLevel raw k c d := by
    induction k with
    | zero => exact base
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left
        (min_le_left (bestLevel raw k p b) (raw (k+1) p b)) hx
      exact le_min (h.trans ih) (h.trans ((mul_le_mul_of_nonneg_left
        (bestLevel_le raw k p b) hx).trans (step k)))



  let cutoff : Nat := 30000
  let scale : Nat := 1000000000000
  let fixedProduct : Nat := 5*7*13*17*19*103*617*398581
  let ceilDiv (n d : Nat) : Nat := (n+d-1)/d
  let universalWeight (p : Nat) : Nat := ceilDiv ((p+1)*scale) (p-1)

  let candidates (absent p : Nat) : Bool :=
    decide (3 < p) &&
    (Nat.gcd (p*(p+1)) (fixedProduct*absent) == 1) &&
    [2,3,5,7,11,13,17,19,23,29,31].all (fun d => p == d || p % d != 0)

  let costAux (k : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ prev n => if n % 3 == 0 then 1 + prev (n/3) else 0) k

  let maxBelow (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun v => v)
      (fun i prev v => prev (max v (f i))) n

  let chain (absent depth : ℕ) : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun p _ => universalWeight p)
      (fun (_ : ℕ) (prev : ℕ → ℕ → ℕ) (p budget : ℕ) =>
        let charge : ℕ := costAux 10 (p+1)
        @ite ℕ (budget < charge) (Nat.decLt budget charge) 0 $
        let count : ℕ := (cutoff+1)/(2*p)
        let boundary : ℕ := 2*p*(count+1)-1
        let best : ℕ := maxBelow (fun k =>
          let r := 2*p*(k+1)-1
          if candidates absent r then prev r (budget-charge) else 0)
          count (universalWeight boundary)
        ceilDiv ((p+1)*best) p) depth

  let leaves (absent : Nat) : List Nat :=
    ((List.range 10).flatMap fun j =>
      (List.range 14).map fun i => 2^(i+1)*3^j-1).filter
      (fun q => decide (q ≤ cutoff) && candidates absent q)

  let rowFor (absent p : Nat) : List Nat :=
    (List.range 10).map (chain absent 15 p)

  let extend (old row : List Nat) : List Nat :=
    (List.range 10).map fun b =>
      maxBelow (fun h => ceilDiv (old[b-h]! * row[h]!) scale) (b+1) old[b]!

  let largeLeaves (table : List ℕ) (n : ℕ) : ℕ :=
    Nat.rec table[0]! (fun b prev => max table[b+1]! (ceilDiv (prev * (cutoff+2)) cutoff)) n

  let bound (absent : Nat) : Nat :=
    let table := (leaves absent).foldl (fun old p => extend old (rowFor absent p))
      (List.replicate 10 scale)
    let tail := ceilDiv (largeLeaves table 9 * 8192) 8191
    ceilDiv (tail * 2^15 * (2^14+1)) (3^9 * 2^14)




  have maxBelow_seed (f : ℕ → ℕ) (n v : ℕ) : v ≤ maxBelow f n v := by
    induction n generalizing v with
    | zero => exact le_rfl
    | succ n ih => exact (le_max_left _ _).trans (ih _)

  have maxBelow_at (f : ℕ → ℕ) {i n : ℕ} (hi : i < n) (v : ℕ) :
      f i ≤ maxBelow f n v := by
    induction n generalizing v with
    | zero => omega
    | succ n ih =>
      by_cases h : i = n
      · subst i
        exact (le_max_right _ _).trans (maxBelow_seed _ _ _)
      · exact ih (by omega) _

  have ceilDiv_upper (n : ℕ) {d : ℕ} (hd : 0 < d) : n ≤ ceilDiv n d * d := by
    have h := Nat.mod_add_div (n+d-1) d
    have hlt := Nat.mod_lt (n+d-1) hd
    unfold ceilDiv
    rw [Nat.mul_comm]
    omega

  have costAux_dvd (k n : ℕ) : 3 ^ costAux k n ∣ n := by
    induction k generalizing n with
    | zero => simp [costAux]
    | succ k ih =>
      by_cases h : n % 3 = 0
      · simp only [costAux, h, beq_self_eq_true, ↓reduceIte]
        obtain ⟨d, hd⟩ := ih (n/3)
        refine ⟨d, ?_⟩
        calc
          n = 3 * (n/3) := by omega
          _ = 3 * (3^costAux k (n/3)*d) := congrArg (3 * ·) hd
          _ = 3^(1+costAux k (n/3))*d := by rw [pow_add, pow_one, Nat.mul_assoc]
      · simp [costAux, h]

  have candidate_of_prime {p absent : ℕ} (hp : p.Prime) (h3 : 3 < p)
      (cop : Nat.gcd (p*(p+1)) (fixedProduct*absent) = 1) : candidates absent p := by
    simp only [candidates, decide_eq_true h3, cop, beq_self_eq_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro d hd
    have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases eq : p = d
    · simp [eq]
    · have hmod : p % d ≠ 0 := by
        intro h
        exact eq ((Nat.dvd_prime_two_le hp hd2).mp (Nat.dvd_of_mod_eq_zero h)).symm
      simp [hmod]



  let scaled (m : ℕ) : ℚ := (m : ℚ) / scale
  let factor (p : ℕ) : ℚ := ((p : ℚ)+1)/p
  let tailRatio (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

  have scale_pos : (0 : ℚ) < scale := by norm_num [scale]
  have scaled_mono {m n : ℕ} (h : m ≤ n) : scaled m ≤ scaled n :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

  have ceilDiv_mono {m n : ℕ} (h : m ≤ n) (d : ℕ) : ceilDiv m d ≤ ceilDiv n d :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

  have factor_bound {p : ℕ} (hp : 0 < p) (m : ℕ) :
      factor p * scaled m ≤ scaled (ceilDiv ((p+1)*m) p) := by
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have h : ((p : ℚ)+1)*m ≤ (ceilDiv ((p+1)*m) p : ℚ) * p := by
      exact_mod_cast ceilDiv_upper ((p+1)*m) hp
    calc
      _ = (((p : ℚ)+1)*m / p) / scale := by unfold factor scaled; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hp').mpr h) scale_pos.le

  have tail_bound_scaled {p : ℕ} (hp : 2 ≤ p) :
      tailRatio p ≤ scaled (universalWeight p) := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    have hd : 0 < p-1 := by omega
    have ht := ceilDiv_upper ((p+1)*scale) hd
    have h : ((p : ℚ)+1)*scale ≤ (universalWeight p : ℚ) * ((p : ℚ)-1) := by
      have eq : ((p-1 : ℕ) : ℚ) = (p : ℚ)-1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      unfold universalWeight
      rw [← eq]
      exact_mod_cast ht
    exact (div_le_div_iff₀ (by linarith : (0:ℚ)<p-1) scale_pos).mpr h

  have small_parent {absent p c k b : ℕ} (hc : 0 < c) (hpp : p ≤ cutoff)
      (hd : 2*c ∣ p+1) (eligible : candidates absent p = true) :
      ceilDiv ((c+1)*chain absent k p b) c ≤
      chain absent (k+1) c (costAux 10 (c+1) + b) := by
    obtain ⟨m, hm⟩ := hd
    cases m with
    | zero => simp at hm
    | succ i =>
      have hden : 0 < 2*c := by omega
      have hi : i < (cutoff+1)/(2*c) := by
        apply (Nat.le_div_iff_mul_le hden).mpr
        rw [Nat.mul_comm, ← hm]
        omega
      have eq : 2*c*(i+1)-1 = p := by omega
      dsimp only [chain, Nat.rec]
      simp only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]
      apply ceilDiv_mono
      apply Nat.mul_le_mul_left
      have h := maxBelow_at (fun j =>
        let r := 2*c*(j+1)-1
        if candidates absent r then chain absent k r b else 0) hi
        (universalWeight (2*c*((cutoff+1)/(2*c)+1)-1))
      simpa only [eq, eligible, ↓reduceIte] using h

  have large_parent_seed (absent k b c : ℕ) :
      ceilDiv ((c+1)*universalWeight (2*c*((cutoff+1)/(2*c)+1)-1)) c ≤
      chain absent (k+1) c (costAux 10 (c+1)+b) := by
    dsimp only [chain, Nat.rec]
    simp only [Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left]
    exact ceilDiv_mono (Nat.mul_le_mul_left _ (maxBelow_seed _ _ _)) _



  let rawLevel (absent depth p b : ℕ) : ℚ :=
    if p ≤ cutoff ∧ depth ≠ 0 then scaled (chain absent depth p b) else tailRatio p

  have factor_nonneg (p : ℕ) : 0 ≤ factor p := by
    unfold factor
    positivity

  have factor_le_tail {p : ℕ} (hp : 2 ≤ p) : factor p ≤ tailRatio p := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    unfold factor tailRatio
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

  have tail_anti {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) : tailRatio n ≤ tailRatio m := by
    have hm' : (1:ℚ) < m := by exact_mod_cast hm
    have hmn' : (m:ℚ) ≤ n := by exact_mod_cast hmn
    unfold tailRatio
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

  have factor_tail_step {p c : ℕ} (hc : 2 ≤ c) (grow : 2*c ≤ p+1) :
      factor c * tailRatio p ≤ tailRatio c := by
    have hc' : (1 : ℚ) < c := by exact_mod_cast hc
    have grow' : 2*(c : ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast grow
    have hp' : (1 : ℚ) < p := by linarith
    unfold factor tailRatio
    rw [div_mul_div_comm]
    apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
    have h : ((p:ℚ)+1)*((c:ℚ)-1) ≤ (c:ℚ)*((p:ℚ)-1) := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (c:ℚ)+1)]

  have raw_small {absent k p b : ℕ} (hp : 2 ≤ p) (hT : p ≤ cutoff) :
      rawLevel absent k p b ≤ scaled (chain absent k p b) := by
    cases k with
    | zero => simpa [rawLevel, chain] using tail_bound_scaled hp
    | succ k => simp [rawLevel, hT]

  have raw_nonneg {absent k p b : ℕ} (hp : 2 ≤ p) : 0 ≤ rawLevel absent k p b := by
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp
    unfold rawLevel
    split
    · exact div_nonneg (Nat.cast_nonneg _) scale_pos.le
    · exact div_nonneg (by positivity : 0 ≤ (p : ℚ)+1) (by linarith)

  have raw_step {absent p c b : ℕ} (hc : 2 ≤ c) (hpc : 2*c ≤ p+1)
      (hd : 2*c ∣ p+1) (eligible : candidates absent p = true) (k : ℕ) :
      factor c * rawLevel absent k p b ≤
        rawLevel absent (k+1) c (costAux 10 (c+1) + b) := by
    have hp : 2 ≤ p := by omega
    by_cases csmall : c ≤ cutoff
    · conv_rhs => simp only [rawLevel, if_pos (show c ≤ cutoff ∧ k+1 ≠ 0 from ⟨csmall, Nat.succ_ne_zero k⟩)]
      by_cases psmall : p ≤ cutoff
      · exact (mul_le_mul_of_nonneg_left (raw_small hp psmall) (factor_nonneg c)).trans
          ((factor_bound (by omega) _).trans
            (scaled_mono (small_parent (by omega) psmall hd eligible)))
      · have large : cutoff < p := by omega
        obtain ⟨m,hm⟩ := hd
        have hden : 0 < 2*c := by omega
        have hlt : (cutoff+1)/(2*c) < m := by
          apply (Nat.div_lt_iff_lt_mul hden).mpr
          rw [Nat.mul_comm, ← hm]
          omega
        let t := 2*c*((cutoff+1)/(2*c)+1)-1
        have ht : 2 ≤ t := by
          dsimp [t]
          rw [Nat.mul_add_one]
          omega
        have ht_le : t ≤ p := by
          have h := Nat.mul_le_mul_left (2*c) (show (cutoff+1)/(2*c)+1 ≤ m by omega)
          dsimp [t]
          omega
        rw [show rawLevel absent k p b = tailRatio p by simp [rawLevel, psmall]]
        exact (mul_le_mul_of_nonneg_left ((tail_anti ht ht_le).trans (tail_bound_scaled ht)) (factor_nonneg c)).trans
          ((factor_bound (p := c) (by omega) (universalWeight t)).trans
            (scaled_mono (large_parent_seed absent k b c)))
    · have plarge : ¬p ≤ cutoff := by omega
      simpa [rawLevel, plarge, csmall] using factor_tail_step hc hpc




  have raw_single {absent p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
      factor p ≤ rawLevel absent k p (costAux 10 (p+1)) := by
    by_cases hT : p ≤ cutoff
    · cases k with
      | zero => simpa [rawLevel] using factor_le_tail hp
      | succ k =>
        let t := 2*p*((cutoff+1)/(2*p)+1)-1
        have ht : 2 ≤ t := by dsimp [t]; rw [Nat.mul_add_one]; omega
        have ht' : (1 : ℚ) < t := by exact_mod_cast ht
        have h1 : 1 ≤ tailRatio t := by
          apply (le_div_iff₀ (by linarith : (0 : ℚ) < t-1)).mpr
          linarith
        have hbase := mul_le_mul_of_nonneg_left (h1.trans (tail_bound_scaled ht)) (factor_nonneg p)
        rw [mul_one] at hbase
        simp only [rawLevel, hT, Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        have hseed := large_parent_seed absent k 0 p
        rw [Nat.add_zero] at hseed
        exact hbase.trans ((factor_bound (p := p) (by omega) (universalWeight t)).trans
          (scaled_mono hseed))
    · simpa [rawLevel, hT] using factor_le_tail hp


  have allocated_product (absent depth : ℕ) (P : Finset ℕ) (g : ℕ → ℕ)
      (lower : ∀ p ∈ P, 2 ≤ p)
      (elig : ∀ p ∈ P, candidates absent p = true)
      (dvd : ∀ p ∈ P, g p ∈ P → 2*g p ∣ p+1)
      (grow : ∀ p ∈ P, g p ∈ P → 2*g p ≤ p+1)
      (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r) :
      ∃ b : ℕ → ℕ, (∑ q ∈ P.filter (fun q => g q ∉ P), b q) =
          ∑ p ∈ P, costAux 10 (p+1) ∧
        (∀ q ∈ P.filter (fun q => g q ∉ P), costAux 10 (q+1) ≤ b q) ∧
        (∏ p ∈ P, factor p) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), rawLevel absent depth q (b q) := by
    let R := rawLevel absent
    obtain ⟨b,he,hown,hm⟩ := OMA.ChainBudget.path_bound_with_leaf_cost g (fun p => costAux 10 (p+1))
      factor (bestLevel R depth) P
      (fun p hp hgp => by have := grow p hp hgp; have := lower _ hgp; omega)
      unique (fun p _ => factor_nonneg p)
      (fun p hp b => le_bestLevel R (fun _ => raw_nonneg (lower p hp)) depth)
      (fun p hp => le_bestLevel R (raw_single (lower p hp)) depth)
      (fun p hp hgp b => bestLevel_step R (factor_nonneg _)
        (by simpa [R,rawLevel] using factor_tail_step (lower _ hgp) (grow p hp hgp))
        (raw_step (lower _ hgp) (grow p hp hgp) (dvd p hp hgp) (elig p hp)) depth)
    refine ⟨b,he,hown,hm.trans ?_⟩
    apply Finset.prod_le_prod
    · intro q hq
      exact le_bestLevel R
        (fun _ => raw_nonneg (lower q (Finset.mem_filter.mp hq).1)) depth
    · exact fun q _ => bestLevel_le R depth q (b q)




  have rowFor_at {absent p h : ℕ} (hh : h < 10) :
      (rowFor absent p)[h]! = chain absent 15 p h := by
    simp [rowFor, getElem!_pos, hh]

  have extend_keep (old row : List ℕ) {b : ℕ} (hb : b < 10) :
      old[b]! ≤ (extend old row)[b]! := by
    simpa [extend, getElem!_pos, hb] using
      (maxBelow_seed (fun h => ceilDiv (old[b-h]! * row[h]!) scale) (b+1) old[b]!)

  have extend_pick (old row : List ℕ) {b h : ℕ} (hh : h ≤ b) (hb : b < 10) :
      ceilDiv (old[b-h]! * row[h]!) scale ≤ (extend old row)[b]! := by
    simpa [extend, getElem!_pos, hb] using
      (maxBelow_at (fun h => ceilDiv (old[b-h]! * row[h]!) scale)
        (show h < b+1 by omega) old[b]!)

  have scaled_nonneg (m : ℕ) : 0 ≤ scaled m :=
    div_nonneg (Nat.cast_nonneg _) scale_pos.le

  have scaled_mul (m n : ℕ) :
      scaled m * scaled n ≤ scaled (ceilDiv (m*n) scale) := by
    have h : (m:ℚ)*n ≤ (ceilDiv (m*n) scale : ℚ)*scale := by
      exact_mod_cast ceilDiv_upper (m*n) (show 0 < scale by decide)
    calc
      _ = ((m:ℚ)*n / scale) / scale := by unfold scaled; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ scale_pos).mpr h) scale_pos.le


  have small_leaf_product (absent : ℕ) (b : ℕ → ℕ) (todo : List ℕ) (Q : Finset ℕ)
      (old : List ℕ) (r : ℕ) (sub : ∀ p ∈ Q, p ∈ todo) (cap : r + ∑ q ∈ Q, b q < 10) :
      scaled old[r]! * (∏ q ∈ Q, scaled (chain absent 15 q (b q))) ≤
        scaled ((todo.foldl (fun t p => extend t (rowFor absent p)) old)[r+∑ q ∈ Q, b q]!) := by
    classical
    induction todo generalizing Q old r with
    | nil =>
      have : Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by simpa using sub q hq)
      subst Q
      simp
    | cons p todo ih =>
      let t := extend old (rowFor absent p)
      change _ ≤ scaled ((todo.foldl (fun a q => extend a (rowFor absent q)) t)[_]!)
      by_cases hp : p ∈ Q
      · have hs := Finset.add_sum_erase Q b hp
        have sub' : ∀ q ∈ Q.erase p, q ∈ todo := by
          intro q hq
          exact (List.mem_cons.mp (sub q (Finset.mem_of_mem_erase hq))).resolve_left
            (Finset.ne_of_mem_erase hq)
        have hcap : r+b p+∑ q ∈ Q.erase p, b q < 10 := by omega
        have hr : r+b p < 10 := by omega
        have hd := extend_pick old (rowFor absent p) (show b p ≤ r+b p by omega) hr
        rw [Nat.add_sub_cancel, rowFor_at (show b p < 10 by omega)] at hd
        have hfirst := (scaled_mul old[r]! (chain absent 15 p (b p))).trans (scaled_mono hd)
        have hrest := ih (Q.erase p) t (r+b p) sub' hcap
        rw [← Finset.mul_prod_erase Q (fun q => scaled (chain absent 15 q (b q))) hp, ← mul_assoc]
        have hnon : 0 ≤ ∏ q ∈ Q.erase p, scaled (chain absent 15 q (b q)) :=
          Finset.prod_nonneg fun _ _ => scaled_nonneg _
        exact (mul_le_mul_of_nonneg_right hfirst hnon).trans
          ((by simpa only [Nat.add_assoc, hs] using hrest) : _)
      · have sub' : ∀ q ∈ Q, q ∈ todo := by
          intro q hq
          exact (List.mem_cons.mp (sub q hq)).resolve_left (fun e => hp (e ▸ hq))
        have hnon : 0 ≤ ∏ q ∈ Q, scaled (chain absent 15 q (b q)) :=
          Finset.prod_nonneg fun _ _ => scaled_nonneg _
        exact (mul_le_mul_of_nonneg_right (scaled_mono
          (extend_keep old (rowFor absent p) (show r < 10 by omega))) hnon).trans
          (ih Q t r sub' cap)




  let smallTable (absent : ℕ) : List ℕ :=
    (leaves absent).foldl (fun t p => extend t (rowFor absent p)) (List.replicate 10 scale)

  have small_at_budget {absent : ℕ} (Q : Finset ℕ) (b : ℕ → ℕ) {u : ℕ}
      (hu : u < 10) (hcost : ∑ q ∈ Q, b q ≤ u) (sub : ∀ p ∈ Q, p ∈ leaves absent) :
      (∏ q ∈ Q, scaled (chain absent 15 q (b q))) ≤ scaled (smallTable absent)[u]! := by
    let r := u - ∑ q ∈ Q, b q
    have he : r + ∑ q ∈ Q, b q = u := Nat.sub_add_cancel hcost
    have hr : r < 10 := by omega
    have h := small_leaf_product absent b (leaves absent) Q (List.replicate 10 scale) r sub (by omega)
    rw [he] at h
    have hv : (List.replicate 10 scale)[r]! = scale := by
      rw [getElem!_pos (List.replicate 10 scale) r (by simpa only [List.length_replicate] using hr)]
      exact List.getElem_replicate _
    rw [hv, show scaled scale = 1 by exact div_self scale_pos.ne', one_mul] at h
    exact h

  have leaf_in_list {q absent i j : ℕ} (pos : 0 < i) (hsize : q ≤ cutoff)
      (hp : candidates absent q = true) (shape : q+1 = 2^i * 3^j) : q ∈ leaves absent := by
    have h2 : 0 < 2^i := Nat.pow_pos (by decide)
    have h3 : 0 < 3^j := Nat.pow_pos (by decide)
    have hi : i ≤ 14 := by
      by_contra! nope
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 15 ≤ i by omega)
      have hle := Nat.le_mul_of_pos_right (2^i) h3
      norm_num [cutoff] at hpow hsize
      omega
    have hj : j < 10 := by
      by_contra! nope
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) nope
      have hle := Nat.le_mul_of_pos_left (3^j) h2
      norm_num [cutoff] at hpow hsize
      omega
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩, by simp [hsize,hp]⟩
    apply List.mem_map.mpr
    exact ⟨i-1,List.mem_range.mpr (by omega), by rw [show i-1+1=i by omega, ← shape]; omega⟩

  have scaled_mul_ratio (m a : ℕ) {d : ℕ} (hd : 0 < d) :
      scaled m * ((a : ℚ)/d) ≤ scaled (ceilDiv (m*a) d) := by
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have h : (m : ℚ)*a ≤ (ceilDiv (m*a) d : ℚ)*d := by exact_mod_cast ceilDiv_upper (m*a) hd
    calc
      _ = ((m:ℚ)*a/d)/scale := by unfold scaled; ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hd').mpr h) scale_pos.le

  have large_leaf_product (table : List ℕ) (u n : ℕ) :
      scaled table[u]! * tailRatio (cutoff+1)^n ≤ scaled (largeLeaves table (u+n)) := by
    induction n with
    | zero =>
      simp only [pow_zero, mul_one, Nat.add_zero]
      cases u with
      | zero => exact le_rfl
      | succ u => exact scaled_mono (le_max_left _ _)
    | succ n ih =>
      have hT : tailRatio (cutoff+1) = ((cutoff+2 : ℕ) : ℚ)/cutoff := by norm_num [tailRatio,cutoff]
      have hn : 0 ≤ tailRatio (cutoff+1) := by rw [hT]; positivity
      rw [pow_succ, ← mul_assoc]
      apply (mul_le_mul_of_nonneg_right ih hn).trans
      rw [hT]
      exact (scaled_mul_ratio _ _ (by decide : 0 < cutoff)).trans
        (scaled_mono (le_max_right _ _))




  let tailEnvelope (a : ℕ) : ℚ := ((a:ℚ)+1)/((a:ℚ)-3)

  have spaced_tail (Q : Finset ℕ) (a : ℕ) (ha : 4 ≤ a) (floor : ∀ q ∈ Q, a ≤ q)
      (gap : ∀ q ∈ Q, ∀ r ∈ Q, q < r → 2*q+1 ≤ r) :
      (∏ q ∈ Q, tailRatio q) ≤ tailEnvelope a := by
    classical
    induction Q using Finset.strongInductionOn generalizing a with
    | _ Q ih =>
      have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
      by_cases hQ : Q = ∅
      · subst Q; rw [Finset.prod_empty]
        exact (le_div_iff₀ (by linarith : (0:ℚ)<a-3)).mpr (by linarith)
      let q := Q.min' (Finset.nonempty_iff_ne_empty.mpr hQ)
      have hq : q ∈ Q := Q.min'_mem _
      have hqa := floor q hq
      have hq' : (a:ℚ) ≤ q := by exact_mod_cast hqa
      have bound := ih (Q.erase q) (Finset.erase_ssubset hq) (2*q+1) (by omega)
        (fun r hr => gap q hq r (Finset.mem_of_mem_erase hr)
          (lt_of_le_of_ne (Q.min'_le r (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr).symm))
        (fun x hx y hy h => gap x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) h)
      rw [← Finset.mul_prod_erase Q tailRatio hq]
      have pos : 0 ≤ tailRatio q := div_nonneg (by positivity : 0 ≤ (q:ℚ)+1) (by linarith)
      apply (mul_le_mul_of_nonneg_left bound pos).trans
      calc
        _ ≤ tailEnvelope q := by
          unfold tailEnvelope tailRatio
          push_cast
          rw [div_mul_div_comm]
          apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
          nlinarith
        _ ≤ tailEnvelope a := by
          unfold tailEnvelope
          apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          nlinarith

  have mersenne_tail (M : Finset ℕ) (large : ∀ p ∈ M, cutoff < p)
      (shape : ∀ p ∈ M, ∃ k : ℕ, p+1 = 2^k) :
      (∏ p ∈ M, tailRatio p) ≤ (8192:ℚ)/8191 := by
    apply (spaced_tail M 32767 (by decide) ?_ ?_).trans (by norm_num [tailEnvelope])
    · intro p hp
      obtain ⟨k,eq⟩ := shape p hp
      have hk : 15 ≤ k := by
        by_contra! nope
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 14 by omega)
        have hbig := large p hp
        norm_num [cutoff] at h hbig
        omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      norm_num at h; omega
    · intro p hp r hr hpr
      obtain ⟨i,hi⟩ := shape p hp
      obtain ⟨j,hj⟩ := shape r hr
      have hij : i < j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
      rw [pow_succ] at h
      omega




  let finalMass (absent : ℕ) : ℕ := ceilDiv (largeLeaves (smallTable absent) 9 * 8192) 8191

  have cost_pos_of_three {n : ℕ} (hd : 3 ∣ n) : 1 ≤ costAux 10 n := by
    change 1 ≤ if n % 3 == 0 then 1 + costAux 9 (n/3) else 0
    simp [Nat.mod_eq_zero_of_dvd hd]

  have terminal_product (absent : ℕ) (L : Finset ℕ) (b : ℕ → ℕ)
      (hp : ∀ q ∈ L, 2 ≤ q) (eligible : ∀ q ∈ L, candidates absent q = true)
      (shape : ∀ q ∈ L, ∃ i j : ℕ, 0 < i ∧ q+1 = 2^i*3^j)
      (own : ∀ q ∈ L, costAux 10 (q+1) ≤ b q) (budget : ∑ q ∈ L, b q ≤ 9) :
      (∏ q ∈ L, rawLevel absent 15 q (b q)) ≤ scaled (finalMass absent) := by
    classical
    let S := L.filter (fun q => q ≤ cutoff)
    let G := L.filter (fun q => ¬ q ≤ cutoff)
    let mers (q : ℕ) := ∃ k : ℕ, q+1 = 2^k
    let M := G.filter mers
    let U := G.filter (fun q => ¬mers q)
    let T := smallTable absent
    have sL : S ⊆ L := Finset.filter_subset _ _
    have gL : G ⊆ L := Finset.filter_subset _ _
    have mG : M ⊆ G := Finset.filter_subset _ _
    have uG : U ⊆ G := Finset.filter_subset _ _
    have gross : U.card ≤ ∑ q ∈ G, b q := by
      calc U.card = ∑ _q ∈ U, 1 := by simp
           _ ≤ ∑ q ∈ U, b q := by
             apply Finset.sum_le_sum
             intro q hq
             have hqL := gL (uG hq)
             obtain ⟨i,j,hi,he⟩ := shape q hqL
             cases j with
             | zero => exact False.elim ((Finset.mem_filter.mp hq).2 ⟨i,by simpa using he⟩)
             | succ j =>
               apply (cost_pos_of_three ?_).trans (own q hqL)
               rw [he, pow_succ, ← Nat.mul_assoc]
               exact Nat.dvd_mul_left _ _
           _ ≤ ∑ q ∈ G, b q := Finset.sum_le_sum_of_subset_of_nonneg uG (by simp)
    have splitCost : (∑ q ∈ S, b q) + ∑ q ∈ G, b q = ∑ q ∈ L, b q :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hu : U.card ≤ 9 := by omega
    have small : (∏ q ∈ S, rawLevel absent 15 q (b q)) ≤ scaled T[9-U.card]! := by
      apply (Finset.prod_le_prod ?_ ?_).trans
        (small_at_budget S b (by omega) (by omega) ?_)
      · exact fun q hq => raw_nonneg (hp q (sL hq))
      · exact fun q hq => raw_small (hp q (sL hq)) (Finset.mem_filter.mp hq).2
      · intro q hq
        obtain ⟨i,j,hi,he⟩ := shape q (sL hq)
        exact leaf_in_list hi (Finset.mem_filter.mp hq).2 (eligible q (sL hq)) he
    have raw_eq (q : ℕ) (hq : q ∈ G) : rawLevel absent 15 q (b q) = tailRatio q := by
      simp [rawLevel, (Finset.mem_filter.mp hq).2]
    have mBound : (∏ q ∈ M, rawLevel absent 15 q (b q)) ≤ (8192:ℚ)/8191 := by
      rw [Finset.prod_congr rfl (fun q hq => raw_eq q (mG hq))]
      exact mersenne_tail _ (fun q hq => lt_of_not_ge (Finset.mem_filter.mp (mG hq)).2)
        (fun _ hq => (Finset.mem_filter.mp hq).2)
    have uBound : (∏ q ∈ U, rawLevel absent 15 q (b q)) ≤ tailRatio (cutoff+1)^U.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · exact fun q hq => raw_nonneg (hp q (gL (uG hq)))
      · intro q hq
        rw [raw_eq q (uG hq)]
        exact tail_anti (by decide) (Nat.lt_of_not_ge (Finset.mem_filter.mp (uG hq)).2)
    have uPos : 0 ≤ ∏ q ∈ U, rawLevel absent 15 q (b q) :=
      Finset.prod_nonneg fun q hq => raw_nonneg (hp q (gL (uG hq)))
    have mPos : 0 ≤ ∏ q ∈ M, rawLevel absent 15 q (b q) :=
      Finset.prod_nonneg fun q hq => raw_nonneg (hp q (gL (mG hq)))
    have su := (mul_le_mul small uBound uPos (scaled_nonneg _)).trans
      (large_leaf_product T (9-U.card) U.card)
    rw [Nat.sub_add_cancel hu] at su
    have all := (mul_le_mul su mBound mPos (scaled_nonneg _)).trans
      (scaled_mul_ratio (largeLeaves T 9) 8192 (by decide : 0 < 8191))
    have parts (f : ℕ → ℚ) : (∏ q ∈ L, f q) =
        ((∏ q ∈ S, f q)*(∏ q ∈ U, f q))*(∏ q ∈ M, f q) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => q ≤ cutoff) f]
      change (∏ q ∈ S, f q) * (∏ q ∈ G, f q) = _
      rw [← Finset.prod_filter_mul_prod_filter_not G mers f]
      change (∏ q ∈ S, f q)*((∏ q ∈ M, f q)*(∏ q ∈ U, f q)) = _
      ac_rfl
    rw [parts]
    exact all





  have normalized_obstruction (absent a : ℕ) (P : Finset ℕ) (g : ℕ → ℕ)
      (ha : 14 ≤ a) (lower : ∀ p ∈ P, 2 ≤ p)
      (elig : ∀ p ∈ P, candidates absent p = true)
      (dvd : ∀ p ∈ P, g p ∈ P → 2*g p ∣ p+1)
      (grow : ∀ p ∈ P, g p ∈ P → 2*g p ≤ p+1)
      (unique : ∀ p ∈ P, ∀ r ∈ P, g p ∈ P → g p = g r → p = r)
      (shape : ∀ q ∈ P, g q ∉ P → ∃ i j : ℕ, 0 < i ∧ q+1 = 2^i*3^j)
      (budget : ∑ p ∈ P, costAux 10 (p+1) ≤ 9)
      (num : bound absent < 2*scale) :
      (1 + 1/(2:ℚ)^a) * (2^15/3^9) * (∏ p ∈ P, factor p) < 2 := by
    obtain ⟨b,hs,hown,hm⟩ := allocated_product absent 15 P g lower elig dvd grow unique
    let L := P.filter (fun q => g q ∉ P)
    have sub : L ⊆ P := Finset.filter_subset _ _
    have terminal := terminal_product absent L b (fun q hq => lower q (sub hq))
      (fun q hq => elig q (sub hq)) (fun q hq => shape q (sub hq) (Finset.mem_filter.mp hq).2)
      hown (hs.le.trans budget)
    have hp := hm.trans terminal
    let D : ℚ := ((2^15*(2^14+1) : ℕ):ℚ) / ((3^9*2^14 : ℕ):ℚ)
    have hd : (1 + 1/(2:ℚ)^a) * (2^15/3^9) ≤ D := by
      have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^14)
        (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha)
      calc _ ≤ (1+1/(2:ℚ)^14)*(2^15/3^9) :=
              mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℚ)) inv) (by norm_num)
           _ = D := by norm_num [D]
    have hpos : 0 ≤ ∏ p ∈ P, factor p := Finset.prod_nonneg (fun p _ => factor_nonneg p)
    have hmass := mul_le_mul hd hp hpos (by norm_num [D] : 0 ≤ D)
    have end_eq : bound absent = ceilDiv (finalMass absent * (2^15*(2^14+1))) (3^9*2^14) := by
      change ceilDiv ((finalMass absent * 2^15) * (2^14+1)) _ = _
      rw [Nat.mul_assoc]
    have hout : D * scaled (finalMass absent) ≤ scaled (bound absent) := by
      rw [end_eq, mul_comm]
      exact scaled_mul_ratio (finalMass absent) (2^15*(2^14+1)) (by decide : 0 < 3^9*2^14)
    apply (hmass.trans hout).trans_lt
    apply (div_lt_iff₀ scale_pos).mpr
    exact_mod_cast num




  have noEleven_numeric : bound 11 = 1998728997099 := by decide +kernel

  have saturated_impossible {a absent : ℕ} {P : Finset ℕ}
      (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
      (E : (2^a+1)*2^15*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^9*(∏ p ∈ P,p))
      (budget : (∑ p ∈ P,(p+1).factorization 3) ≤ 9)
      (c2 : (fixedProduct*absent).Coprime 2) (c3 : (fixedProduct*absent).Coprime 3)
      (avoid : ∀ p ∈ P, ¬p ∣ absent) (num : bound absent < 2*scale) : False := by
    classical
    have odd (p : ℕ) (hp : p ∈ P) : p % 2 = 1 :=
      ((prime p hp).1.eq_two_or_odd).resolve_left (prime p hp).2.1
    have even (p : ℕ) (hp : p ∈ P) : 2 ∣ p+1 := by have := odd p hp; omega
    have ha : 14 ≤ a := by
      have cp : (2^15 : ℕ).Coprime (3^9*(∏ p ∈ P,p)) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.mul_right (by decide : Nat.Coprime 2 (3^9))
        exact Nat.Coprime.prod_right (fun p hp =>
          (Nat.coprime_primes Nat.prime_two (prime p hp).1).mpr (prime p hp).2.1.symm)
      have dv : 2^15 ∣ 2^(a+1)*(3^9*(∏ p ∈ P,p)) := by
        rw [← mul_assoc, ← E]
        exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
      have val := Nat.le_of_dvd (by positivity : 0 < 2^(a+1)) (cp.dvd_of_dvd_mul_right dv)
      by_contra! low
      have small := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ 14 by omega)
      omega
    have pr (p : ℕ) (hp : p ∈ P) := (prime p hp).1
    have lower (p : ℕ) (hp : p ∈ P) : 3 < p := by
      have h := (prime p hp).2.2
      have h2 := (prime p hp).2.1
      have h3 : p ≠ 3 := fun e => h (mem_insert.mpr (Or.inl e))
      have := (pr p hp).two_le
      omega
    have cp (p : ℕ) (hp : p ∈ P) : (fixedProduct*absent).Coprime p := by
      apply Nat.Coprime.symm
      apply (pr p hp).coprime_iff_not_dvd.mpr
      intro hd
      rcases (pr p hp).dvd_mul.mp hd with hd | hd
      · have h := (prime p hp).2.2
        simp only [mem_insert, mem_singleton] at h
        simp only [fixedProduct, (pr p hp).dvd_mul,
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 5),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 7),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 13),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 17),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 19),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 103),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 617),
          Nat.prime_dvd_prime_iff_eq (pr p hp) (by norm_num : Nat.Prime 398581)] at hd
        tauto
      · exact avoid p hp hd
    have balanceCop : (fixedProduct*absent).Coprime (2^(a+1)*3^9*(∏ p ∈ P,p)) :=
      ((c2.pow_right _).mul_right (c3.pow_right _)).mul_right (Nat.Coprime.prod_right cp)
    have eligible (p : ℕ) (hp : p ∈ P) : candidates absent p = true := by
      apply candidate_of_prime (pr p hp) (lower p hp)
      have dv : p+1 ∣ 2^(a+1)*3^9*(∏ p ∈ P,p) := by
        rw [← E]
        exact (dvd_prod_of_mem (fun x : ℕ => x+1) hp).mul_left _
      exact ((cp p hp).mul_right (balanceCop.of_dvd_right dv)).symm.gcd_eq_one
    obtain ⟨closed,_,inject,_,_,_,_,_⟩ := facts (fun p hp => ⟨pr p hp,(prime p hp).2.1⟩)
      (prime_dvd_prime_pow (e:=9) Nat.prime_three) E
    obtain ⟨g,hg⟩ := exists_child {3}
    have mem (p : ℕ) (hp : p ∈ P) (h1 : g p ≠ 1) : g p ∈ P := by
      obtain ⟨hc,h2,h3⟩ := (hg p).2.2.1 h1
      exact closed _ hc h2 h3 p hp (hg p).1
    have edges (p : ℕ) (hp : p ∈ P) (hgP : g p ∈ P) : 2*g p ∣ p+1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes Nat.prime_two (pr _ hgP)).mpr (prime _ hgP).2.1.symm)
        (even p hp) (hg p).1
    have inj (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (hgP : g p ∈ P) (he : g p = g r) :
        p = r := by
      have nc : g p ≠ 1 := fun e => Nat.not_prime_one (e ▸ pr _ hgP)
      obtain ⟨hc,h2,h3⟩ := (hg p).2.2.1 nc
      exact inject _ hc h2 h3 p hp r hr (hg p).1 (he ▸ (hg r).1)
    have shape (p : ℕ) (hp : p ∈ P) (terminal : g p ∉ P) :
        ∃ i j : ℕ, 0 < i ∧ p+1 = 2^i*3^j := by
      have eq : g p = 1 := by_contra fun h => terminal (mem p hp h)
      obtain ⟨i,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (M := p+1) (z := 3) (by omega)
        (fun c hc h2 hd => mem_singleton.mp ((hg p).2.1 eq c hc h2 hd))
      refine ⟨i,j,?_,he⟩
      by_contra! hi
      have iz : i = 0 := by omega
      rw [iz,pow_zero,one_mul] at he
      have hd := even p hp
      rw [he] at hd
      exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)
    have charge : (∑ p ∈ P, costAux 10 (p+1)) ≤ 9 :=
      (sum_le_sum (fun p hp => (Nat.prime_three.pow_dvd_iff_le_factorization
          (show p+1 ≠ 0 by omega)).mp (costAux_dvd 10 (p+1)))).trans budget
    have lt := normalized_obstruction absent a P g ha (fun p hp => (pr p hp).two_le)
      eligible edges (fun p hp hm => Nat.le_of_dvd (by omega) (edges p hp hm)) inj shape charge num
    have hY : (0 : ℚ) < ∏ p ∈ P, (p:ℚ) :=
      prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
    have castE := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at castE
    rw [pow_succ (2:ℚ) a] at castE
    have bad : (1 + 1/(2:ℚ)^a) * (2^15/3^9) * (∏ p ∈ P, factor p) = 2 := by
      simp only [factor, prod_div_distrib]
      field_simp
      linarith only [castE]
    exact (ne_of_lt lt) bad




  classical
  obtain ⟨P, sub, prime, E, budget⟩ := OMA.E1052.Thirteen.saturated hn unique he
  by_contra missing
  apply saturated_impossible prime E budget (absent := 11) (by decide) (by decide) _
    (by rw [noEleven_numeric]; decide)
  intro p hp dv
  have eq : p = 11 := (Nat.prime_dvd_prime_iff_eq (prime p hp).1 (by norm_num)).mp dv
  exact missing (eq ▸ Nat.dvd_of_mem_primeFactors (sub hp))
end OMA.ChainCertificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n hn huniq he _ _ _ _ missing
  exact (missing (OMA.ChainCertificate.eleven_dvd_of_exponent_thirteen hn huniq he)).elim
