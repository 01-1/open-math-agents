import OMAStatements.S_oeis_a182749
import Mathlib.Tactic

-- Credit: @FransDevelopment
namespace OMA.R_oeis_a182749_R1
open OMA.S_oeis_a182749
noncomputable section



theorem scaled (k t c s : ℕ) (ht : 2 ≤ t) (hc : 0 < c) (hs : s ≤ c) :
    k+s ≤ c*t^k := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    have hp : 0 < c*t^k := Nat.mul_pos hc (pow_pos (by omega) _)
    have hh := Nat.mul_le_mul_left (c*t^k) ht
    omega

theorem unchanged (t e : ℕ) (ht : 2 ≤ t) : e+1 ≤ t^e := by
  simpa using scaled e t 1 1 ht (by decide) (by decide)

theorem single_odd (p a : ℕ) (hp : 3 ≤ p) :
    a+3 ≤ p^(a+1) ∧ p*p^(a+1) = p^(a+2) := by
  constructor
  · simpa [pow_succ, Nat.mul_comm] using scaled a p p 3 (by omega) (by omega) hp
  · ring

theorem single_binary (a : ℕ) :
    a+4 ≤ 2^(a+2) ∧ 2*2^(a+2) = (2:ℕ)^(a+3) := by
  constructor
  · simpa [pow_add, Nat.mul_comm] using scaled a 2 4 4 (by decide) (by decide) (by decide)
  · ring

/-- A repeated smallest base p: n contains p^(a+2), P^(c+1). -/
theorem repeated_min (p P a c : ℕ) (hp : 2 ≤ p) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dP := p*P^c
    a+3 ≤ dp ∧ c+2 ≤ dP ∧ P ∣ dp ∧ p*dp*dP = p^(a+2)*P^(c+1) := by
  dsimp only
  refine ⟨scaled a p P 3 hp (by omega) hP, scaled c P p 2 (by omega) (by omega) hp, ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

/-- A repeated largest base P: n contains p^(a+1), P^(c+2). -/
theorem repeated_max (p P a c : ℕ) (hp : 2 ≤ p) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dP := P^(c+1)
    a+2 ≤ dp ∧ c+3 ≤ dP ∧ P ∣ dp ∧ p*dp*dP = p^(a+1)*P^(c+2) := by
  dsimp only
  refine ⟨scaled a p P 2 hp (by omega) (by omega), (single_odd P c hP).1, ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

/-- An interior repeated base r: n contains p^(a+1), r^(b+2), P^(c+1). -/
theorem repeated_interior (p r P a b c : ℕ) (hp : 2 ≤ p) (hr : 3 ≤ r) (hP : 3 ≤ P) :
    let dp := P*p^a
    let dr := r^(b+1)
    let dP := r*P^c
    a+2 ≤ dp ∧ b+3 ≤ dr ∧ c+2 ≤ dP ∧ P ∣ dp ∧
      p*dp*dr*dP = p^(a+1)*r^(b+2)*P^(c+1) := by
  dsimp only
  refine ⟨scaled a p P 2 hp (by omega) (by omega), (single_odd r b hr).1,
    scaled c P r 2 (by omega) (by omega) (by omega), ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring

theorem fresh_coprime (n q : ℕ) (d : ℕ → ℕ) (hq : q.Prime)
    (hbig : ∀ t ∈ n.primeFactors, t < q) : (∏ t ∈ n.primeFactors, t^(d t-1)).Coprime q := by
  apply Nat.Coprime.prod_left
  intro t ht
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ht) hq).2 (hbig t ht).ne).pow_left _

/-- Replacing finitely many prime-power budgets suffices to allocate all factors. -/
private theorem extend_budgets (s k : Finset ℕ) (e f : ℕ → ℕ) (p P : ℕ)
    (hk : k ⊆ s) (hp : p ∈ k) (ht : ∀ t ∈ s, 2 ≤ t)
    (hl : ∀ t ∈ k, e t + 1 ≤ f t) (ha : P ∣ f p)
    (hm : p * (∏ t ∈ k, f t) = ∏ t ∈ k, t ^ e t) :
    ∃ d : ℕ → ℕ, P ∣ d p ∧ (∀ t ∈ s, e t + 1 ≤ d t) ∧
      p * (∏ t ∈ s, d t) = ∏ t ∈ s, t ^ e t := by
  classical
  let d (t : ℕ) := if t ∈ k then f t else t ^ e t
  refine ⟨d, by simpa [d, hp] using ha, ?_, ?_⟩
  · intro t h
    by_cases hh : t ∈ k
    · simpa [d, hh] using hl t hh
    · simpa [d, hh] using unchanged t (e t) (ht t h)
  · have htail : (∏ t ∈ s \ k, d t) = ∏ t ∈ s \ k, t ^ e t :=
      Finset.prod_congr rfl fun t h => by simp [d, (Finset.mem_sdiff.mp h).2]
    have hhead : (∏ t ∈ k, d t) = ∏ t ∈ k, f t :=
      Finset.prod_congr rfl fun t h => by simp [d, h]
    rw [← Finset.prod_sdiff (f := d) hk, ← Finset.prod_sdiff (f := fun t => t ^ e t) hk,
      htail, hhead, mul_left_comm, hm]

/-- An explicit allocation for every positive nonsquarefree index other than four. -/
theorem factorization_allocation (n : ℕ) (hn : n ≠ 0) (hs : ¬ Squarefree n) (h4 : n ≠ 4) :
    ∃ (p P : ℕ) (d : ℕ → ℕ), p ∈ n.primeFactors ∧ P ∈ n.primeFactors ∧
      (∀ t ∈ n.primeFactors, p ≤ t ∧ t ≤ P) ∧ P ∣ d p ∧
      (∀ t ∈ n.primeFactors, n.factorization t + 1 ≤ d t) ∧
      p * (∏ t ∈ n.primeFactors, d t) = n := by
  classical
  rw [Nat.squarefree_iff_factorization_le_one hn] at hs
  push Not at hs
  obtain ⟨r, hr⟩ := hs
  have hrmem : r ∈ n.primeFactors := by
    change r ∈ n.factorization.support
    exact Finsupp.mem_support_iff.mpr (by omega)
  let s := n.primeFactors
  have hne : s.Nonempty := ⟨r, hrmem⟩
  let p := s.min' hne
  let P := s.max' hne
  have hp : p ∈ s := Finset.min'_mem _ _
  have hP : P ∈ s := Finset.max'_mem _ _
  have hb (t : ℕ) (h : t ∈ s) : p ≤ t ∧ t ≤ P :=
    ⟨Finset.min'_le _ _ h, Finset.le_max' _ _ h⟩
  have ht (t : ℕ) (h : t ∈ s) : 2 ≤ t := (Nat.prime_of_mem_primeFactors h).two_le
  have he (t : ℕ) (h : t ∈ s) : 0 < n.factorization t := by
    change t ∈ n.factorization.support at h
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have hnprod := Nat.prod_primeFactors_pow_factorization hn
  suffices hall : ∃ d : ℕ → ℕ, P ∣ d p ∧ (∀ t ∈ s, n.factorization t + 1 ≤ d t) ∧
      p * (∏ t ∈ s, d t) = ∏ t ∈ s, t ^ n.factorization t by
    obtain ⟨d, h1, h2, h3⟩ := hall
    exact ⟨p, P, d, hp, hP, hb, h1, h2, h3.trans hnprod.symm⟩
  have hp2 := ht p hp
  have hmin := hb r hrmem
  have heP := he P hP
  have hep := he p hp
  by_cases hsing : p = P
  · have hpr : r = p := by omega
    have hset : s = {p} := by
      ext t
      simp only [Finset.mem_singleton]
      exact ⟨fun h => by have := hb t h; omega, fun h => by simpa [h] using hp⟩
    have hn_eq : n = p ^ n.factorization p := by
      change n = ∏ t ∈ s, t ^ n.factorization t at hnprod
      simpa [hset] using hnprod
    have hrep : 2 ≤ n.factorization p := by rw [hpr] at hr; omega
    obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+2 := ⟨n.factorization p - 2, by omega⟩
    have hlow : a+3 ≤ p^(a+1) := by
      by_cases hpbin : p = 2
      · have hpos : a ≠ 0 := by
          intro h
          rw [ha, h, hpbin] at hn_eq
          norm_num at hn_eq
          omega
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
        simpa [hpbin, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (single_binary b).1
      · exact (single_odd p a (by omega)).1
    refine ⟨fun _ => p^(a+1), ?_, ?_, ?_⟩
    · rw [← hsing, pow_succ]
      exact dvd_mul_left _ _
    · intro t h
      have hv : t = p := by simpa [hset] using h
      simpa [hv, ha, Nat.add_assoc] using hlow
    · simp [hset, ha, pow_succ, Nat.mul_comm]
  · have hpP : p ≠ P := hsing
    have hPp : P ≠ p := Ne.symm hpP
    have h3P : 3 ≤ P := by have := hb P hP; omega
    have hp_cases (f : ℕ → ℕ)
        (hlp : n.factorization p + 1 ≤ f p)
        (hlP : n.factorization P + 1 ≤ f P) (hanchor : P ∣ f p)
        (hm : p * f p * f P = p^(n.factorization p)*P^(n.factorization P)) :
        ∃ d : ℕ → ℕ, P ∣ d p ∧ (∀ t ∈ s, n.factorization t + 1 ≤ d t) ∧
          p * (∏ t ∈ s, d t) = ∏ t ∈ s, t ^ n.factorization t := by
      apply extend_budgets s {p,P} _ f _ _ (by
        intro t h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hp
        · exact hP) (by simp) ht
      · intro t h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hlp
        · exact hlP
      · exact hanchor
      · simpa [hpP, Nat.mul_assoc] using hm
    by_cases hrp : r = p
    · obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+2 :=
        ⟨n.factorization p - 2, by simpa [hrp] using (show n.factorization r = n.factorization r - 2 + 2 by omega)⟩
      obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+1 := ⟨n.factorization P-1, by omega⟩
      obtain ⟨h1,h2,h3,h4'⟩ := repeated_min p P a c hp2 h3P
      apply hp_cases (fun t => if t=p then P*p^a else p*P^c)
      · simpa [ha, hc, hPp, Nat.add_assoc] using h1
      · simpa [ha, hc, hPp, Nat.add_assoc] using h2
      · simp
      · simpa [ha, hc, hPp, Nat.add_assoc] using h4'
    · by_cases hrP : r = P
      · obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+1 := ⟨n.factorization p-1, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+2 :=
          ⟨n.factorization P-2, by simpa [hrP] using (show n.factorization r = n.factorization r - 2 + 2 by omega)⟩
        obtain ⟨h1,h2,h3,h4'⟩ := repeated_max p P a c hp2 h3P
        apply hp_cases (fun t => if t=p then P*p^a else P^(c+1))
        · simpa [ha, hc, hPp, Nat.add_assoc] using h1
        · simpa [ha, hc, hPp, Nat.add_assoc] using h2
        · simp
        · simpa [ha, hc, hPp, Nat.add_assoc] using h4'
      · have h3r : 3 ≤ r := by omega
        obtain ⟨a, ha⟩ : ∃ a, n.factorization p = a+1 := ⟨n.factorization p-1, by omega⟩
        obtain ⟨b, hb'⟩ : ∃ b, n.factorization r = b+2 := ⟨n.factorization r-2, by omega⟩
        obtain ⟨c, hc⟩ : ∃ c, n.factorization P = c+1 := ⟨n.factorization P-1, by omega⟩
        obtain ⟨h1,h2,h3,h4',h5⟩ := repeated_interior p r P a b c hp2 h3r h3P
        let f (t : ℕ) := if t=p then P*p^a else if t=r then r^(b+1) else r*P^c
        apply extend_budgets s {p,r,P} _ f _ _
          (by
            intro t h
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · exact hp
            · exact hrmem
            · exact hP) (by simp) ht
        · intro t h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · simpa [f, ha, Nat.add_assoc] using h1
          · simpa [f, hrp, hb', Nat.add_assoc] using h2
          · simpa [f, hPp, Ne.symm hrP, hc, Nat.add_assoc] using h3
        · simp [f]
        · simpa [f, hpP, Ne.symm hrp, hrp, hrP, hPp, Ne.symm hrP, ha, hb', hc, Nat.mul_assoc] using h5


/-- Exact denominator and divisor count of the base constructed on the
prime support of n. Each d(r) is the divisor factor assigned to prime r. -/
theorem assigned_base_specs (n : ℕ) (hn : n ≠ 0) (d : ℕ → ℕ)
    (hd : ∀ r ∈ n.primeFactors, n.factorization r+1 ≤ d r) :
    n ∣ (∏ r ∈ n.primeFactors, r^(d r-1)) ∧
      (∏ r ∈ n.primeFactors, r^(d r-1)).divisors.card = ∏ r ∈ n.primeFactors, d r := by
  constructor
  · calc
      n = ∏ r ∈ n.primeFactors, r^n.factorization r := Nat.prod_primeFactors_pow_factorization hn
      _ ∣ _ := by
        apply Finset.prod_dvd_prod_of_dvd
        intro r hr
        have := hd r hr
        exact pow_dvd_pow r (by omega)
  · rw [← ArithmeticFunction.sigma_zero_apply]
    calc
      _ = ∏ r ∈ n.primeFactors, ArithmeticFunction.sigma 0 (r^(d r-1)) := by
        apply ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma
        intro x hx y hy hxy
        exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hx)
          (Nat.prime_of_mem_primeFactors hy) hxy
      _ = _ := by
        apply Finset.prod_congr rfl
        intro r hr
        rw [ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hr)]
        have := hd r hr
        omega


/-- A uniform bound for the cost of increasing the least prime factor. -/
theorem sixteen_mul_pow_three_le (p : ℕ) (hp : 2 ≤ p) :
    16 * p * 3 ^ (p - 1) ≤ 10 ^ p := by
  have aux (k : ℕ) : 16 * (k + 2) * 3 ^ (k + 1) ≤ 10 ^ (k + 2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      calc
        16 * (k + 1 + 2) * 3 ^ (k + 1 + 1)
            = (16 * (k + 1 + 2) * 3) * 3 ^ (k + 1) := by rw [pow_succ 3 (k+1)]; ring
        _ ≤ (10 * (16 * (k + 2))) * 3 ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 * (16 * (k + 2) * 3 ^ (k + 1)) := by ring
        _ ≤ 10 * 10 ^ (k + 2) := Nat.mul_le_mul_left _ ih
        _ = 10 ^ (k + 1 + 2) := by rw [show k+1+2 = (k+2)+1 by omega, pow_succ 10 (k+2)]; ring
  simpa only [show p-2+2 = p by omega, show p-2+1 = p-1 by omega] using aux (p-2)

/-- If the initial multiple is small enough, the lower decimal threshold
allows a fresh prime of size larger than three to the m-th power. -/
theorem decimal_budget (p m B : ℕ) (hp : 2 ≤ p) (hm : 3 ≤ m) (hB : B ≤ (4*p)^m) :
    B * 3 ^ ((p-1)*m) < 10 ^ (p*m-1) := by
  have hscaled : 4^m * (B * 3^((p-1)*m)) ≤ 10^(p*m) := calc
    4^m * (B * 3^((p-1)*m)) ≤ 4^m * ((4*p)^m * (3^(p-1))^m) := by rw [pow_mul]; gcongr
    _ = (16*p*3^(p-1))^m := by
      simp only [show 16*p*3^(p-1) = 4*((4*p)*3^(p-1)) by ring, mul_pow]
    _ ≤ (10^p)^m := Nat.pow_le_pow_left (sixteen_mul_pow_three_le p hp) _
    _ = 10^(p*m) := (pow_mul _ _ _).symm
  have h4 : 10 < 4^m := lt_of_lt_of_le (by decide : 10 < 4^3)
    (Nat.pow_le_pow_right (by decide) hm)
  have hpm : 0 < p*m := Nat.mul_pos (by omega) (by omega)
  have hten : 10^(p*m) = 10 * 10^(p*m-1) := by
    conv_lhs => rw [show p*m = (p*m-1)+1 by omega, pow_succ]
    exact Nat.mul_comm _ _
  by_contra! h
  have hle := Nat.mul_le_mul_left (4^m) h
  have hlt := Nat.mul_lt_mul_of_pos_right h4 (show 0 < 10^(p*m-1) by positivity)
  omega


/-- The linear terms and constant term of a product fit inside the product. -/
theorem one_add_sum_le_product (w : List ℕ) :
    1 + w.sum ≤ (w.map (fun a => a+1)).prod := by
  induction w with
  | nil => decide
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    calc
      1 + (a + t.sum) ≤ (a+1) * (1+t.sum) := by nlinarith [Nat.zero_le (a*t.sum)]
      _ ≤ _ := Nat.mul_le_mul_left _ ih

/-- A tail entry (r,e) represents r^e in B and contributes e+1 to the
divisor count. The anchor's assigned factor bounds every tail base. -/
theorem tail_powers_le (a : ℕ) (t : List (ℕ × ℕ)) (hb : ∀ z ∈ t, z.1 ≤ a) :
    (t.map (fun z => z.1^z.2)).prod ≤ 2^(a*(t.map Prod.snd).sum) := by
  induction t with
  | nil => simp
  | cons z t ih =>
    have hz : z.1 ≤ 2^a := (hb z (by simp)).trans (Nat.lt_two_pow_self (n := a)).le
    have ht := ih (fun w hw => hb w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    calc
      z.1^z.2 * (t.map (fun w => w.1^w.2)).prod
          ≤ (2^a)^z.2 * 2^(a*(t.map Prod.snd).sum) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hz _) ht
      _ = 2^(a*(z.2+(t.map Prod.snd).sum)) := by
        rw [← pow_mul, ← pow_add, Nat.mul_add]

/-- With the largest prime assigned to the anchor, every tail base is at
most a. For m = a times the product of the remaining divisor-count factors,
this bounds the whole base by (2p)^m. -/
theorem assigned_base_bound (p a : ℕ) (t : List (ℕ × ℕ)) (hp : 0 < p)
    (hb : ∀ z ∈ t, z.1 ≤ a) :
    p^(a-1) * (t.map (fun z => z.1^z.2)).prod ≤
      (2*p)^(a*(t.map (fun z => z.2+1)).prod) := by
  let T := (t.map (fun z => z.2+1)).prod
  let S := (t.map Prod.snd).sum
  have hs : 1 + S ≤ T := by
    simpa only [S,T,List.map_map,Function.comp_def] using one_add_sum_le_product (t.map Prod.snd)
  have hstem : a ≤ a*T := calc
    a = a*1 := by simp
    _ ≤ a*T := Nat.mul_le_mul_left a (by omega)
  change p^(a-1) * _ ≤ (2*p)^(a*T)
  calc
    _ ≤ p^(a*T) * 2^(a*S) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hp (by omega)) (tail_powers_le a t hb)
    _ ≤ p^(a*T) * 2^(a*T) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left a (by omega)))
    _ = _ := by rw [mul_pow]; exact Nat.mul_comm _ _


/-- Finite-prime-support version of the base bound. This consumes exactly
the assigned divisor factors d(r) on the support of n. -/
theorem assigned_base_bound_finset (s : Finset ℕ) (p : ℕ) (d : ℕ → ℕ)
    (hp0 : 0 < p) (hp : p ∈ s) (hd : ∀ r ∈ s, 0 < d r) (hr : ∀ r ∈ s, r ≤ d p) :
    (∏ r ∈ s, r^(d r-1)) ≤ (2*p)^(∏ r ∈ s, d r) := by
  let t := (s.erase p).toList.map (fun r => (r,d r-1))
  have ht : ∀ z ∈ t, z.1 ≤ d p := by
    intro z hz
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hz
    exact hr r (Finset.mem_of_mem_erase (Finset.mem_toList.mp hmem))
  have hb := assigned_base_bound p (d p) t hp0 ht
  simp only [t, List.map_map, Function.comp_def, Finset.prod_map_toList] at hb
  have he : (∏ r ∈ s.erase p, (d r-1+1)) = ∏ r ∈ s.erase p, d r := by
    apply Finset.prod_congr rfl
    intro r h
    have := hd r (Finset.mem_of_mem_erase h)
    omega
  rw [he] at hb
  simpa only [Finset.mul_prod_erase s (fun r => r^(d r-1)) hp, Finset.mul_prod_erase s d hp] using hb


/-- Multiplying a baseline by one new prime power multiplies its divisor count
by the chosen factor and preserves divisibility by the index. -/
theorem candidate_of_prime_power_window {n b p m q : ℕ} (hp : 0 < p)
    (hn : n = p * m) (hd : n ∣ b) (hc : b.divisors.card = m)
    (hq : q.Prime) (hcop : Nat.Coprime b q)
    (hl : 10 ^ (n - 1) ≤ b * q ^ (p - 1)) (hu : b * q ^ (p - 1) < 10 ^ n) :
    Candidate n (b * q ^ (p - 1)) := by
  refine ⟨dvd_mul_of_dvd_left hd _, hl, hu, ?_⟩
  have hmul : Nat.Coprime b (q ^ (p - 1)) := hcop.pow_right _
  rw [hmul.card_divisors_mul, hc, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hq, hn]
  rw [show p - 1 + 1 = p by omega, Nat.mul_comm]


/-- Bertrand supplies the new prime when its exponent is one or two. R bounds
the old prime factors. The size assumption guarantees a fresh prime above R. -/
theorem bertrand_prime_window {n b p R : ℕ} (hn : 0 < n) (hb : 0 < b) (hR : 0 < R)
    (hp : p = 2 ∨ p = 3) (hsize : b * R ^ (p - 1) ≤ 10 ^ (n - 1)) :
    ∃ q : ℕ, q.Prime ∧ R < q ∧ 10 ^ (n - 1) ≤ b * q ^ (p - 1) ∧
      b * q ^ (p - 1) < 10 ^ n := by
  let L : ℕ := 10 ^ (n - 1)
  have hRpow : R ^ (p - 1) ≤ L / b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hsize)
  have hcut : ∃ s : ℕ, R ≤ s ∧ s ^ (p - 1) ≤ L / b ∧
      ∀ q : ℕ, s < q → L / b < q ^ (p - 1) := by
    rcases hp with rfl | rfl
    · exact ⟨L / b, by simpa using hRpow, by simp, by simp⟩
    · refine ⟨(L / b).sqrt, Nat.le_sqrt'.mpr hRpow, Nat.sqrt_le' _, ?_⟩
      intro q hq
      exact Nat.sqrt_lt'.mp hq
  obtain ⟨s, hrs, hs, hs'⟩ := hcut
  obtain ⟨q, hq, hsql, hsqu⟩ := Nat.exists_prime_lt_and_le_two_mul s (by omega)
  refine ⟨q, hq, lt_of_le_of_lt hrs hsql, ?_, ?_⟩
  · simpa [Nat.mul_comm] using ((Nat.div_lt_iff_lt_mul hb).mp (hs' q hsql)).le
  · have h4 : 2 ^ (p - 1) ≤ 4 := by rcases hp with rfl | rfl <;> decide
    have hbase : s ^ (p - 1) * b ≤ L := (Nat.le_div_iff_mul_le hb).mp hs
    have hL : 0 < L := by dsimp [L]; positivity
    calc
      b * q ^ (p - 1) ≤ b * ((2 * s) ^ (p - 1)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsqu _)
      _ = 2 ^ (p - 1) * (s ^ (p - 1) * b) := by rw [mul_pow]; ring
      _ ≤ 4 * L := Nat.mul_le_mul h4 hbase
      _ < 10 * L := by omega
      _ = 10 ^ n := by
        change 10 * 10 ^ (n - 1) = 10 ^ n
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        exact Nat.mul_comm _ _


/-- The power budget gives the logarithmic input of the prime-window lemma. -/
theorem log_large_of_three_power (m p : ℕ) (x : ℝ) (hp : p ≤ m) (hm : 0 < m)
    (hx : (3:ℝ)^m < x) : (p:ℝ) < Real.log x := by
  have h3 : (1:ℝ) < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hl := Real.log_lt_log (by positivity : 0 < (3:ℝ)^m) hx
  rw [Real.log_pow] at hl
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hp' : (p:ℝ) ≤ m := by exact_mod_cast hp
  nlinarith [mul_pos hm' (sub_pos.mpr h3)]

/-- Every four-digit multiple of four has at least five divisors. -/
theorem no_candidate_four : ¬ ∃ m : ℕ, Candidate 4 m := by
  rintro ⟨m, hdiv, hlo, _, hcard⟩
  rcases hdiv with ⟨k, rfl⟩
  norm_num at hlo
  have hk : 250 ≤ k := by omega
  let s : Finset ℕ := {1, 2, 4, 2*k, 4*k}
  have hsub : s ⊆ (4*k).divisors := by
    intro d hd
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨2*k, by omega⟩
    · exact ⟨k, rfl⟩
    · exact ⟨2, by omega⟩
    · exact dvd_refl _
  have hsize : s.card = 5 := by
    simp [s, Finset.card_insert_of_notMem, show 1 ≠ 2*k by omega,
      show 1 ≠ 4*k by omega, show 2 ≠ 2*k by omega, show 2 ≠ 4*k by omega,
      show 4 ≠ 2*k by omega, show 4 ≠ 4*k by omega, show 2*k ≠ 4*k by omega]
  have hle := Finset.card_le_card hsub
  omega


/-- Factor allocation on the primes dividing n constructs a small base B with
the prescribed divisor count before the fresh prime is chosen. -/
theorem baseline_checked : ∀ n : ℕ, 0 < n → ¬ Squarefree n → n ≠ 4 →
  ∃ p m B : ℕ, p.Prime ∧ n=p*m ∧ 3 ≤ m ∧ p ≤ m ∧ 0 < B ∧
    n ∣ B ∧ B.divisors.card=m ∧ B≤(2*p)^m ∧ (∀ t ∈ n.primeFactors, p ≤ t) ∧
    ∀ q : ℕ, q.Prime → m < q → B.Coprime q := by
  intro n hn hs h4
  obtain ⟨p,P,d,hp,hP,hext,hanchor,hd,hprod⟩ :=
    factorization_allocation n hn.ne' hs h4
  let m := ∏ t ∈ n.primeFactors, d t
  let B := ∏ t ∈ n.primeFactors, t^(d t-1)
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 := hprime.two_le
  have hdpos (t : ℕ) (ht : t ∈ n.primeFactors) : 0 < d t := by have := hd t ht; omega
  have hPdp : P ≤ d p := Nat.le_of_dvd (hdpos p hp) hanchor
  have hm : 0 < m := Finset.prod_pos (fun i hi => hdpos i hi)
  have hpP := (hext p hp).2
  have hPm : P ≤ m := Nat.le_of_dvd hm (hanchor.trans (Finset.dvd_prod_of_mem d hp))
  have hpm : p ≤ m := hpP.trans hPm
  have hnpm : p*m=n := hprod
  have hm3 : 3 ≤ m := by
    by_contra! h
    have he : p=2 := by omega
    have he' : m=2 := by omega
    rw [he,he'] at hnpm
    omega
  obtain ⟨hdiv,hcard⟩ := assigned_base_specs n hn.ne' d hd
  have hB : 0 < B := Finset.prod_pos (fun t ht => pow_pos (Nat.prime_of_mem_primeFactors ht).pos _)
  have hsmall : B ≤ (2*p)^m := assigned_base_bound_finset _ p d hprime.pos hp hdpos
    (fun t ht => (hext t ht).2.trans hPdp)
  refine ⟨p,m,B,hprime,hnpm.symm,hm3,hpm,hB,hdiv,hcard,hsmall,(fun t ht => (hext t ht).1),?_⟩
  intro q hq hbig
  exact fresh_coprime n q d hq (fun t ht => lt_of_le_of_lt ((hext t ht).2.trans hPm) hbig)

/-- Unconditional infinite part of Schoenfield's conjecture: every eligible
index divisible by 2 or 3 admits a witness using Bertrand alone. -/
theorem small_prime_families (n : ℕ) (hn : 0 < n) (hs : ¬ Squarefree n)
    (h4 : n ≠ 4) (h23 : 2 ∣ n ∨ 3 ∣ n) : ∃ W, Candidate n W := by
  obtain ⟨p,m,B,hp,hnpm,hm3,hpm,hB,hdiv,hcard,hsize,hmin,hfresh⟩ :=
    baseline_checked n hn hs h4
  have hlo := hp.two_le
  have hPS : p=2 ∨ p=3 := by
    rcases h23 with h | h
    · have ht := hmin 2 (Nat.mem_primeFactors.mpr ⟨by decide,h,hn.ne'⟩)
      omega
    · have ht := hmin 3 (Nat.mem_primeFactors.mpr ⟨by decide,h,hn.ne'⟩)
      omega
  have hbudget := decimal_budget p m B hlo hm3
    (hsize.trans (Nat.pow_le_pow_left (by omega : 2*p ≤ 4*p) m))
  have hb : B*(3^m)^(p-1) ≤ 10^(p*m-1) := by
    rw [← pow_mul, Nat.mul_comm m]
    exact hbudget.le
  obtain ⟨q,hq,hlarge,hl,hu⟩ :=
    bertrand_prime_window (n:=p*m) (by omega) hB (by positivity) hPS hb
  have hfloor := unchanged 3 m (by decide)
  have hmq : m < q := by omega
  exact ⟨_,candidate_of_prime_power_window hp.pos hnpm hdiv hcard hq (hfresh q hq hmq)
    (hnpm.symm ▸ hl) (hnpm.symm ▸ hu)⟩



end
end OMA.R_oeis_a182749_R1

namespace OMA.R_oeis_a182749_R2

theorem prime_of_theta_rise {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hrise : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ y := by
  classical
  by_contra hnone
  have heq : Nat.primesLE ⌊x⌋₊ = Nat.primesLE ⌊y⌋₊ := by
    ext p
    constructor
    · exact fun hp => Nat.primesLE_mono (Nat.floor_le_floor hxy) hp
    · intro hp
      obtain ⟨hp_le, hp_prime⟩ := Nat.mem_primesLE.mp hp
      have hpy := (Nat.le_floor_iff (hx.trans hxy)).mp hp_le
      have hpx : (p : ℝ) ≤ x := le_of_not_gt fun h => hnone ⟨p, hp_prime, h, hpy⟩
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx).mpr hpx, hp_prime⟩
  rw [Chebyshev.theta_eq_sum_primesLE x, Chebyshev.theta_eq_sum_primesLE y, heq] at hrise
  exact (lt_irrefl _ hrise)

end OMA.R_oeis_a182749_R2

namespace A182749

open OMA.S_oeis_a182749
open OMA.R_oeis_a182749_R1

private theorem prime_window (bound : (∀ x : ℝ, (2 : ℝ) ^ 626 ≤ x →
      |Chebyshev.theta x - x| ≤ x / (5 * Real.log x ^ 2))) {x : ℝ}
    (hx : (2 : ℝ) ^ 626 ≤ x) (hl : 1 < Real.log x) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ (q : ℝ) ≤ x * (1 + 1 / Real.log x) := by
  have hx0 : 0 < x := (by positivity : 0 < (2 : ℝ) ^ 626).trans_le hx
  let u : ℝ := 1 / Real.log x
  have hu : 0 < u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    exact (div_le_iff₀ (by linarith : 0 < Real.log x)).2 (by linarith)
  let y := x * (1 + u)
  have hxy : x ≤ y := by dsimp [y]; nlinarith [mul_pos hx0 hu]
  have hy0 := hx0.trans_le hxy
  have hy2 : y ≤ 2 * x := by
    dsimp [y]
    nlinarith [mul_le_mul_of_nonneg_left hu1 hx0.le]
  have hlog := Real.log_le_log hx0 hxy
  have hd (z : ℝ) (hz : x ≤ z) :
      z / (5 * Real.log z ^ 2) ≤ z * u / 5 := by
    have hlogz := Real.log_le_log hx0 hz
    have hlogz₁ : 1 ≤ Real.log z := by linarith
    have hs : Real.log x ≤ Real.log z ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log z) (sub_nonneg.mpr hlogz₁)]
    calc
      z / (5 * Real.log z ^ 2) ≤ z / (5 * Real.log x) := by
        exact div_le_div_of_nonneg_left (hx0.le.trans hz) (by positivity) (by linarith)
      _ = z * u / 5 := by dsimp [u]; ring
  have hb₁ := (abs_le.mp (bound x hx)).2.trans (hd x le_rfl)
  have hb₂ := hd y hxy
  have hb₃ := (abs_le.mp (bound y (hx.trans hxy))).1
  have hlow : -(y * u / 5) ≤ Chebyshev.theta y - y := (neg_le_neg hb₂).trans hb₃
  have hgap : y = x + x * u := by dsimp [y]; ring
  apply OMA.R_oeis_a182749_R2.prime_of_theta_rise hx0.le hxy
  nlinarith [mul_pos hx0 hu, mul_le_mul_of_nonneg_right hy2 hu.le]

/-- The exact conjecture follows from the external estimate and the finite
    cases with least prime factor at least five and complementary factor below 396. -/
theorem schoenfield_of_bound_and_finite (bound : (∀ x : ℝ, (2 : ℝ) ^ 626 ≤ x →
      |Chebyshev.theta x - x| ≤ x / (5 * Real.log x ^ 2)))
    (finite : ∀ p m : ℕ, p.Prime → 5 ≤ p → p ≤ m → m < 396 →
      (∀ q ∈ (p * m).primeFactors, p ≤ q) → ¬ Squarefree (p * m) →
      ∃ W, Candidate (p * m) W) :
    type_of% @OMA.S_oeis_a182749.main := by
  intro n hn hs
  constructor
  · rintro hw rfl
    exact no_candidate_four hw
  · intro h4
    by_cases h23 : 2 ∣ n ∨ 3 ∣ n
    · exact small_prime_families n hn hs h4 h23
    obtain ⟨p, m, B, hp, rfl, hm3, hpm, hB, hdiv, hcard, hsize, hmin, hfresh⟩ :=
      baseline_checked n hn hs h4
    have hp5 : 5 ≤ p := by
      have hp2 := hp.two_le
      have hnp2 : p ≠ 2 := fun h => h23 (Or.inl ⟨m, by rw [h]⟩)
      have hnp3 : p ≠ 3 := fun h => h23 (Or.inr ⟨m, by rw [h]⟩)
      have hnp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      omega
    by_cases hm : m < 396
    · exact finite p m hp hp5 hpm hm hmin hs
    let k := p - 1
    let L : ℝ := 10 ^ (p * m - 1)
    let x : ℝ := (L / (B : ℝ)) ^ (1 / (k : ℝ))
    have hk : 0 < k := by dsimp [k]; omega
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hbr : (0 : ℝ) < B := by exact_mod_cast hB
    have ha : 0 < L / (B : ℝ) := by dsimp [L]; positivity
    have hx : 0 < x := Real.rpow_pos_of_pos ha _
    have hBx : (B : ℝ) * x ^ k = L := by
      rw [← Real.rpow_natCast]
      dsimp only [x]
      rw [← Real.rpow_mul ha.le, one_div_mul_cancel hkr.ne', Real.rpow_one]
      field_simp
    have budget := decimal_budget p m B hp.two_le hm3
      (hsize.trans (Nat.pow_le_pow_left (by omega : 2 * p ≤ 4 * p) m))
    have hx3 : (3 : ℝ) ^ m < x := by
      by_contra! h
      have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h k) hbr.le
      rw [hBx, ← pow_mul, Nat.mul_comm m k] at H
      have H' : (B : ℝ) * 3 ^ (k * m) < L := by
        dsimp only [L, k]
        exact_mod_cast budget
      linarith
    have hx2 : (2 : ℝ) ^ 626 ≤ x := calc
      (2 : ℝ) ^ 626 ≤ (3 : ℝ) ^ 396 := by
        change (2 : ℝ) ^ (200 + 200 + 226 : ℕ) ≤ (3 : ℝ) ^ (198 + 198 : ℕ)
        simp only [pow_add]
        norm_num
      _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ x := hx3.le
    have hlp := log_large_of_three_power m p x hpm (by omega) hx3
    have hpr : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    obtain ⟨q, hq, hlo, hhi⟩ := prime_window bound hx2 (by linarith)
    have hqm : m < q := by
      have hq3 : 3 ^ m < q := by exact_mod_cast hx3.trans hlo
      have := unchanged 3 m (by decide)
      omega
    have hl : 10 ^ (p * m - 1) ≤ B * q ^ (p - 1) := by
      have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hlo.le k) hbr.le
      rw [hBx] at H
      dsimp only [L, k] at H
      exact_mod_cast H
    have hu : B * q ^ (p - 1) < 10 ^ (p * m) := by
      have hlpos : 0 < Real.log x := by linarith
      have hratio : (q : ℝ) / x ≤ 1 + 1 / Real.log x :=
        (div_le_iff₀ hx).mpr (by simpa only [mul_comm x] using hhi)
      have hfrac : (k : ℝ) * (1 / Real.log x) < 1 := by
        have hcast : (k : ℝ) = (p : ℝ) - 1 := by
          dsimp [k]
          rw [Nat.cast_sub (by omega : 1 ≤ p)]
          norm_num
        rw [hcast, ← mul_div_assoc, div_lt_iff₀ hlpos]
        linarith
      have hqpow : ((q : ℝ) / x) ^ k < 10 := calc
        _ ≤ (Real.exp (1 / Real.log x)) ^ k :=
          pow_le_pow_left₀ (by positivity)
            (hratio.trans (by simpa only [add_comm] using Real.add_one_le_exp (1 / Real.log x))) _
        _ = Real.exp ((k : ℝ) * (1 / Real.log x)) := (Real.exp_nat_mul _ _).symm
        _ < Real.exp 1 := Real.exp_lt_exp.mpr hfrac
        _ < 10 := Real.exp_one_lt_three.trans (by norm_num)
      have H := mul_lt_mul_of_pos_right hqpow (show 0 < (B : ℝ) * x ^ k by positivity)
      rw [div_pow] at H
      have he : ((q : ℝ) ^ k / x ^ k) * ((B : ℝ) * x ^ k) = (B : ℝ) * q ^ k := by
        field_simp
      rw [he, hBx] at H
      have he' : 10 * L = (10 : ℝ) ^ (p * m) := by
        dsimp [L]
        conv_rhs => rw [show p * m = (p * m - 1) + 1 by
          have := Nat.mul_pos hp.pos (by omega : 0 < m)
          omega, pow_succ]
        ring
      rw [he'] at H
      exact_mod_cast H
    exact ⟨_, candidate_of_prime_power_window hp.pos rfl hdiv hcard hq
      (hfresh q hq hqm) hl hu⟩

end A182749



namespace A182749

/-- A power-of-two order certificate proves primality if its certified order
    exceeds the square root of the candidate. -/
theorem prime_of_proth_certificate (u r a : ℕ) (hu : 0 < u) (hu_lt : u < 2 ^ (r + 1))
    (ha : (a : ZMod (u * 2 ^ (r + 1) + 1)) ^ (u * 2 ^ r) = -1) :
    Nat.Prime (u * 2 ^ (r + 1) + 1) := by
  let n := u * 2 ^ (r + 1) + 1
  by_contra hnot
  have hn : 2 ≤ n := by
    dsimp [n]
    have : 0 < u * 2 ^ (r + 1) := by positivity
    omega
  let q := n.minFac
  have hqprime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ n := Nat.minFac_dvd n
  have hq2 : 2 < q := by
    have hqge := hqprime.two_le
    by_contra! hqle
    have heq : q = 2 := by omega
    rw [heq, show n = u * 2 ^ r * 2 + 1 by simp [n, pow_succ, Nat.mul_assoc]] at hqdvd
    omega
  let : Fact q.Prime := ⟨hqprime⟩
  let : Fact (2 < q) := ⟨hq2⟩
  let b : ZMod q := (a : ZMod q) ^ u
  have hb : b ^ 2 ^ r = -1 := by
    have hm := congrArg (ZMod.castHom hqdvd (ZMod q)) ha
    simpa only [b, ← pow_mul, map_pow, map_natCast, map_neg, map_one] using hm
  have hpow : b ^ 2 ^ (r + 1) = 1 := by rw [pow_succ (2 : ℕ), pow_mul, hb]; norm_num
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have horder : orderOf b = 2 ^ (r + 1) :=
    orderOf_eq_prime_pow (p := 2) (hb ▸ ZMod.neg_one_ne_one) hpow
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hb
    exact neg_ne_zero.mpr one_ne_zero hb.symm
  have hdvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb0)
  rw [horder] at hdvd
  have hless : 2 ^ (r + 1) < q := by
    have hle : 2 ^ (r + 1) ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hs : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have hu' : u + 1 ≤ 2 ^ (r + 1) := by omega
  have hnsq : n ≤ (2 ^ (r + 1)) ^ 2 := by
    have h1 := Nat.mul_le_mul_right (2 ^ (r + 1)) hu'
    dsimp [n]
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [pow_two]
    have h2 : 0 < 2 ^ (r + 1) := by positivity
    omega
  exact (not_lt_of_ge (hs.trans hnsq)) (Nat.pow_lt_pow_left hless (by decide))

end A182749


namespace A182749

open OMA.S_oeis_a182749 OMA.R_oeis_a182749_R1

private theorem chunk_pow (b e : ℕ) (_he : 256 < e) :
    b ^ e = ((b ^ 128) ^ 128) ^ (e / 128 / 128) *
      (b ^ 128) ^ ((e / 128) % 128) * b ^ (e % 128) := by
  have h : 128 * 128 * (e / 128 / 128) + 128 * ((e / 128) % 128) + e % 128 = e := by omega
  conv_lhs => rw [← h]
  simp only [pow_add, pow_mul]

private theorem prime_of_literal_certificate (u r a n e : ℕ)
    (hn : n = u * 2 ^ (r + 1) + 1) (he : e = u * 2 ^ r)
    (hu : 0 < u) (hu_lt : u < 2 ^ (r + 1))
    (ha : (a : ZMod n) ^ e = -1) : n.Prime := by
  subst n
  subst e
  exact prime_of_proth_certificate u r a hu hu_lt ha

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_25 : ∃ W, Candidate 25 W := by
  have hq : Nat.Prime 202753 := by
    refine prime_of_literal_certificate 198 9 5 202753 101376
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have hb : (5 ^ 4 : ℕ) = 625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (625 : ℕ).divisors.card = 5 := by
    rw [← hb, h_5]
  exact ⟨_, candidate_of_prime_power_window
    (n := 25) (p := 5) (m := 5) (b := 625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_125 : ∃ W, Candidate 125 W := by
  have hq : Nat.Prime 640000000000156051194249217 := by
    refine prime_of_literal_certificate 18189894035463 44 5 640000000000156051194249217 320000000000078025597124608
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 24 : ℕ).divisors.card = 25 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have hb : (5 ^ 24 : ℕ) = 59604644775390625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (59604644775390625 : ℕ).divisors.card = 25 := by
    rw [← hb, h_5]
  exact ⟨_, candidate_of_prime_power_window
    (n := 125) (p := 5) (m := 25) (b := 59604644775390625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_175 : ∃ W, Candidate 175 W := by
  have hq : Nat.Prime 404061017820884299695201374667482094108673 := by
    refine prime_of_literal_certificate 342252994795396000353 69 5 404061017820884299695201374667482094108673 202030508910442149847600687333741047054336
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_7 : (7 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have hb : (5 ^ 6 * (7 ^ 4) : ℕ) = 37515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (37515625 : ℕ).divisors.card = 35 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 6 : ℕ).Coprime (7 ^ 4)), h_5, h_7]
  exact ⟨_, candidate_of_prime_power_window
    (n := 175) (p := 5) (m := 35) (b := 37515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_245 : ∃ W, Candidate 245 W := by
  have hq : Nat.Prime 48294528841629518714835333003453506227517430436069166284801 := by
    refine prime_of_literal_certificate 152390662956920499275587095450 97 7 48294528841629518714835333003453506227517430436069166284801 24147264420814759357417666501726753113758715218034583142400
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_7 : (7 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have hb : (5 ^ 6 * (7 ^ 6) : ℕ) = 1838265625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (1838265625 : ℕ).divisors.card = 49 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 6 : ℕ).Coprime (7 ^ 6)), h_5, h_7]
  exact ⟨_, candidate_of_prime_power_window
    (n := 245) (p := 5) (m := 49) (b := 1838265625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_275 : ∃ W, Candidate 275 W := by
  have hq : Nat.Prime 514259477226580017746068626985418657416162374650384096084635942913 := by
    refine prime_of_literal_certificate 396171090550238494498064372769913 109 3 514259477226580017746068626985418657416162374650384096084635942913 257129738613290008873034313492709328708081187325192048042317971456
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_11 : (11 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have hb : (5 ^ 10 * (11 ^ 4) : ℕ) = 142978515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (142978515625 : ℕ).divisors.card = 55 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 10 : ℕ).Coprime (11 ^ 4)), h_5, h_11]
  exact ⟨_, candidate_of_prime_power_window
    (n := 275) (p := 5) (m := 55) (b := 142978515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_325 : ∃ W, Candidate 325 W := by
  have hq : Nat.Prime 615384615384615384615384615384615384668643749444581380383910329252795903901697 := by
    refine prime_of_literal_certificate 452113211854725964603360206623940645354 129 5 615384615384615384615384615384615384668643749444581380383910329252795903901697 307692307692307692307692307692307692334321874722290690191955164626397951950848
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_13 : (13 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have hb : (5 ^ 12 * (13 ^ 4) : ℕ) = 6972900390625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (6972900390625 : ℕ).divisors.card = 65 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 12 : ℕ).Coprime (13 ^ 4)), h_5, h_13]
  exact ⟨_, candidate_of_prime_power_window
    (n := 325) (p := 5) (m := 65) (b := 6972900390625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_425 : ∃ W, Candidate 425 W := by
  have hq : Nat.Prime 941176470588235294117647058823529411764705882352976320353469696915947587149506718188674816090379911169 := by
    refine prime_of_literal_certificate 628885814139340152033067404035642795015340442377682 169 3 941176470588235294117647058823529411764705882352976320353469696915947587149506718188674816090379911169 470588235294117647058823529411764705882352941176488160176734848457973793574753359094337408045189955584
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_17 : (17 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have hb : (5 ^ 16 * (17 ^ 4) : ℕ) = 12744293212890625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (12744293212890625 : ℕ).divisors.card = 85 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 16 : ℕ).Coprime (17 ^ 4)), h_5, h_17]
  exact ⟨_, candidate_of_prime_power_window
    (n := 425) (p := 5) (m := 85) (b := 12744293212890625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_475 : ∃ W, Candidate 475 W := by
  have hq : Nat.Prime 1190916684103658988464579978281851013532355263475324693339479902111932483833695044963298974446083043480391362019329 := by
    refine prime_of_literal_certificate 758895894511288418634631263204856375335542015086456695997 189 3 1190916684103658988464579978281851013532355263475324693339479902111932483833695044963298974446083043480391362019329 595458342051829494232289989140925506766177631737662346669739951055966241916847522481649487223041521740195681009664
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_19 : (19 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (5 ^ 18 * (19 ^ 4) : ℕ) = 497135162353515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (497135162353515625 : ℕ).divisors.card = 95 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 18 : ℕ).Coprime (19 ^ 4)), h_5, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 475) (p := 5) (m := 95) (b := 497135162353515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_575 : ∃ W, Candidate 575 W := by
  have hq : Nat.Prime 1967601478084306154854523442378710370183891304872275580071902244161698697456193803788259747078913003664063019078863843894421453321692774401 := by
    refine prime_of_literal_certificate 570174961297810151773576169821245779110592090769690723639240254622800 230 3 1967601478084306154854523442378710370183891304872275580071902244161698697456193803788259747078913003664063019078863843894421453321692774401 983800739042153077427261721189355185091945652436137790035951122080849348728096901894129873539456501832031509539431921947210726660846387200
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 22 : ℕ).divisors.card = 23 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_23 : (23 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 23)]
  have hb : (5 ^ 22 * (23 ^ 4) : ℕ) = 667192935943603515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (667192935943603515625 : ℕ).divisors.card = 115 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 22 : ℕ).Coprime (23 ^ 4)), h_5, h_23]
  exact ⟨_, candidate_of_prime_power_window
    (n := 575) (p := 5) (m := 115) (b := 667192935943603515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_605 : ∃ W, Candidate 605 W := by
  have hq : Nat.Prime 445751975182308817353051686900117990141541957571600396618038964047713313287668189453154205462824272160723517725657631068750541533440168125446225921 := by
    refine prime_of_literal_certificate 15767917328141085405327289878709245387687867005386804145898979304938366120 243 3 445751975182308817353051686900117990141541957571600396618038964047713313287668189453154205462824272160723517725657631068750541533440168125446225921 222875987591154408676525843450058995070770978785800198309019482023856656643834094726577102731412136080361758862828815534375270766720084062723112960
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_11 : (11 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have hb : (5 ^ 10 * (11 ^ 10) : ℕ) = 253295162119140625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (253295162119140625 : ℕ).divisors.card = 121 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 10 : ℕ).Coprime (11 ^ 10)), h_5, h_11]
  exact ⟨_, candidate_of_prime_power_window
    (n := 605) (p := 5) (m := 121) (b := 253295162119140625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_625 : ∃ W, Candidate 625 W := by
  have hq : Nat.Prime 214748364800000000000000000000000000000000000000000000000000000000652039586158535182140258016749336843635871096945869182651891743457281 := by
    refine prime_of_literal_certificate 7965459555662261385144401988838559027955522775963093930369429266955 223 3 214748364800000000000000000000000000000000000000000000000000000000652039586158535182140258016749336843635871096945869182651891743457281 107374182400000000000000000000000000000000000000000000000000000000326019793079267591070129008374668421817935548472934591325945871728640
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 124 : ℕ).divisors.card = 125 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have hb : (5 ^ 124 : ℕ) = 470197740328915003187494614888898271127466222708835008603500682511366903781890869140625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (470197740328915003187494614888898271127466222708835008603500682511366903781890869140625 : ℕ).divisors.card = 125 := by
    rw [← hb, h_5]
  exact ⟨_, candidate_of_prime_power_window
    (n := 625) (p := 5) (m := 125) (b := 470197740328915003187494614888898271127466222708835008603500682511366903781890869140625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_725 : ∃ W, Candidate 725 W := by
  have hq : Nat.Prime 4413793103448275862068965517241379310344827586206896551724137931034482758620689655172651617488989449867235759290495509323823165822953245383317783913352941664351999241561833473 := by
    refine prime_of_literal_certificate 1109387411523282094426498313248208829441461116645392850686725803255083206804973690927539 290 3 4413793103448275862068965517241379310344827586206896551724137931034482758620689655172651617488989449867235759290495509323823165822953245383317783913352941664351999241561833473 2206896551724137931034482758620689655172413793103448275862068965517241379310344827586325808744494724933617879645247754661911582911476622691658891956676470832175999620780916736
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 28 : ℕ).divisors.card = 29 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_29 : (29 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 29)]
  have hb : (5 ^ 28 * (29 ^ 4) : ℕ) = 26348270475864410400390625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (26348270475864410400390625 : ℕ).divisors.card = 145 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 28 : ℕ).Coprime (29 ^ 4)), h_5, h_29]
  exact ⟨_, candidate_of_prime_power_window
    (n := 725) (p := 5) (m := 145) (b := 26348270475864410400390625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_775 : ∃ W, Candidate 775 W := by
  have hq : Nat.Prime 5839333418830844072471488925769075937319935485427398495697258272993992169133861321704825948452547038234089281377284160408962896364828904751696629671790438408433740256203151251498900389889 := by
    refine prime_of_literal_certificate 1399698902738141073621544411983807716119478077242969499013235756700697723951454997825420525706 310 3 5839333418830844072471488925769075937319935485427398495697258272993992169133861321704825948452547038234089281377284160408962896364828904751696629671790438408433740256203151251498900389889 2919666709415422036235744462884537968659967742713699247848629136496996084566930660852412974226273519117044640688642080204481448182414452375848314835895219204216870128101575625749450194944
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 30 : ℕ).divisors.card = 31 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_31 : (31 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 31)]
  have hb : (5 ^ 30 * (31 ^ 4) : ℕ) = 860095955431461334228515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (860095955431461334228515625 : ℕ).divisors.card = 155 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 30 : ℕ).Coprime (31 ^ 4)), h_5, h_31]
  exact ⟨_, candidate_of_prime_power_window
    (n := 775) (p := 5) (m := 155) (b := 860095955431461334228515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_845 : ∃ W, Candidate 845 W := by
  have hq : Nat.Prime 36413290851160673645880746472462448793809740555302685480200273099681383705052344105598543468365953575432377680152021120917247619387309751129086296881729107307598166257838900747813950303427095546823041875969 := by
    refine prime_of_literal_certificate 4064446515426842648411838402883694240199384084912660237024656645523841587629218094544577911143647693317 341 13 36413290851160673645880746472462448793809740555302685480200273099681383705052344105598543468365953575432377680152021120917247619387309751129086296881729107307598166257838900747813950303427095546823041875969 18206645425580336822940373236231224396904870277651342740100136549840691852526172052799271734182976787716188840076010560458623809693654875564543148440864553653799083128919450373906975151713547773411520937984
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_13 : (13 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have hb : (5 ^ 12 * (13 ^ 12) : ℕ) = 5688009063105712890625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (5688009063105712890625 : ℕ).divisors.card = 169 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 12 : ℕ).Coprime (13 ^ 12)), h_5, h_13]
  exact ⟨_, candidate_of_prime_power_window
    (n := 845) (p := 5) (m := 169) (b := 5688009063105712890625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_875 : ∃ W, Candidate 875 W := by
  have hq : Nat.Prime 51719810281073190356176044771097529730548000013785529533318573275089644926614200277957029826839463231454684628981354595134588775824795679141556120213683276764631565558144301929037577760293084821582223451034222593 := by
    refine prime_of_literal_certificate 2818827201403523972155840495978219561409255895765977874583398680684541136055428129669445446711286396226801 352 5 51719810281073190356176044771097529730548000013785529533318573275089644926614200277957029826839463231454684628981354595134588775824795679141556120213683276764631565558144301929037577760293084821582223451034222593 25859905140536595178088022385548764865274000006892764766659286637544822463307100138978514913419731615727342314490677297567294387912397839570778060106841638382315782779072150964518788880146542410791111725517111296
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 34 : ℕ).divisors.card = 35 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_7 : (7 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have hb : (5 ^ 34 * (7 ^ 4) : ℕ) = 1397565938532352447509765625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (1397565938532352447509765625 : ℕ).divisors.card = 175 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 34 : ℕ).Coprime (7 ^ 4)), h_5, h_7]
  exact ⟨_, candidate_of_prime_power_window
    (n := 875) (p := 5) (m := 175) (b := 1397565938532352447509765625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_925 : ∃ W, Candidate 925 W := by
  have hq : Nat.Prime 13837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837838400080779281545484305929967250151063540374666974370502136542763022246295318546855538985370493216236822440209022977 := by
    refine prime_of_literal_certificate 1438499945948699567537180309543009746029255653483338378690895301299462442143767613609809758015998953360841501806 371 3 13837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837837838400080779281545484305929967250151063540374666974370502136542763022246295318546855538985370493216236822440209022977 6918918918918918918918918918918918918918918918918918918918918918918918918918918918918918918918918918918918919200040389640772742152964983625075531770187333487185251068271381511123147659273427769492685246608118411220104511488
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 36 : ℕ).divisors.card = 37 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_37 : (37 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 37)]
  have hb : (5 ^ 36 * (37 ^ 4) : ℕ) = 27272631996311247348785400390625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (27272631996311247348785400390625 : ℕ).divisors.card = 185 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 36 : ℕ).Coprime (37 ^ 4)), h_5, h_37]
  exact ⟨_, candidate_of_prime_power_window
    (n := 925) (p := 5) (m := 185) (b := 27272631996311247348785400390625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1025 : ∃ W, Candidate 1025 W := by
  have hq : Nat.Prime 24975609756097560975609756097560975609756097560975609756097560975609756097560975609756097560975609756097560975609756097561802694613709872815591533783527175773065222603791167341509120157678007443698417198143149093555118491532798917109431172765581313 := by
    refine prime_of_literal_certificate 2361336533444706263913433312979482833884279995151701747248635939844156309815662173696757459925008900553693623480216138743597 411 5 24975609756097560975609756097560975609756097560975609756097560975609756097560975609756097560975609756097560975609756097561802694613709872815591533783527175773065222603791167341509120157678007443698417198143149093555118491532798917109431172765581313 12487804878048780487804878048780487804878048780487804878048780487804878048780487804878048780487804878048780487804878048780901347306854936407795766891763587886532611301895583670754560078839003721849208599071574546777559245766399458554715586382790656
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 40 : ℕ).divisors.card = 41 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_41 : (41 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 41)]
  have hb : (5 ^ 40 * (41 ^ 4) : ℕ) = 25700146579765714704990386962890625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (25700146579765714704990386962890625 : ℕ).divisors.card = 205 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 40 : ℕ).Coprime (41 ^ 4)), h_5, h_41]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1025) (p := 5) (m := 205) (b := 25700146579765714704990386962890625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1075 : ∃ W, Candidate 1075 W := by
  have hq : Nat.Prime 33678015996977891394719284967226298429194046520604530858905117481453722277795293204251089189569883034433818105591957957058675168908446163760781091023260189964442804550829483917978150379173261927780116996822765895307037185801553365097928175677643927886858551297 := by
    refine prime_of_literal_certificate 3036605484272879199833873518727363180982635094252557405644465297525570851982431717306858873022300638568498953051323291013985160626 431 3 33678015996977891394719284967226298429194046520604530858905117481453722277795293204251089189569883034433818105591957957058675168908446163760781091023260189964442804550829483917978150379173261927780116996822765895307037185801553365097928175677643927886858551297 16839007998488945697359642483613149214597023260302265429452558740726861138897646602125544594784941517216909052795978978529337584454223081880390545511630094982221402275414741958989075189586630963890058498411382947653518592900776682548964087838821963943429275648
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 42 : ℕ).divisors.card = 43 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_43 : (43 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 43)]
  have hb : (5 ^ 42 * (43 ^ 4) : ℕ) = 777345348978997208178043365478515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (777345348978997208178043365478515625 : ℕ).divisors.card = 215 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 42 : ℕ).Coprime (43 ^ 4)), h_5, h_43]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1075) (p := 5) (m := 215) (b := 777345348978997208178043365478515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1175 : ∃ W, Candidate 1175 W := by
  have hq : Nat.Prime 61623603739151035317996989514499184359801872356850843699273193689468513104050962033310503623468296616198050150657625198022256686008134251311396414521740556903812422985668009031826994991614894735015187982259636590191663269707055158453721758511024779162188683233978730277583765005926401 := by
    refine prime_of_literal_certificate 5053463564714656410551530314953569563637517199313924466847737145825628320467797816556526182813496193992732514016364513217781847728551700532150 471 7 61623603739151035317996989514499184359801872356850843699273193689468513104050962033310503623468296616198050150657625198022256686008134251311396414521740556903812422985668009031826994991614894735015187982259636590191663269707055158453721758511024779162188683233978730277583765005926401 30811801869575517658998494757249592179900936178425421849636596844734256552025481016655251811734148308099025075328812599011128343004067125655698207260870278451906211492834004515913497495807447367507593991129818295095831634853527579226860879255512389581094341616989365138791882502963200
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 46 : ℕ).divisors.card = 47 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_47 : (47 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 47)]
  have hb : (5 ^ 46 * (47 ^ 4) : ℕ) = 693444377475316287018358707427978515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (693444377475316287018358707427978515625 : ℕ).divisors.card = 235 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 46 : ℕ).Coprime (47 ^ 4)), h_5, h_47]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1175) (p := 5) (m := 235) (b := 693444377475316287018358707427978515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1225 : ∃ W, Candidate 1225 W := by
  have hq : Nat.Prime 5864238885113408615559276563863663586172607797656690588159536439102281448204273820445099271728655312610469378972000748980338430569771726735044973816001462884030057533046519386076815071403824636512225208180346975897241713602470839919029907158360655974518957002299866544032105195165827739963581530113 := by
    refine prime_of_literal_certificate 57327605166020264199115072579651991108121860460845289788045813080192905809507895692762326366002378784374092346280926465837587508436924492941745440459 494 5 5864238885113408615559276563863663586172607797656690588159536439102281448204273820445099271728655312610469378972000748980338430569771726735044973816001462884030057533046519386076815071403824636512225208180346975897241713602470839919029907158360655974518957002299866544032105195165827739963581530113 2932119442556704307779638281931831793086303898828345294079768219551140724102136910222549635864327656305234689486000374490169215284885863367522486908000731442015028766523259693038407535701912318256112604090173487948620856801235419959514953579180327987259478501149933272016052597582913869981790765056
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_7 : (7 ^ 34 : ℕ).divisors.card = 35 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have hb : (5 ^ 6 * (7 ^ 34) : ℕ) = 845577438093001744827494700765625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (845577438093001744827494700765625 : ℕ).divisors.card = 245 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 6 : ℕ).Coprime (7 ^ 34)), h_5, h_7]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1225) (p := 5) (m := 245) (b := 845577438093001744827494700765625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1325 : ∃ W, Candidate 1325 W := by
  have hq : Nat.Prime 154566037735849056603773584905660377358490566037735849056603773584905660377358490566037735849056603773584905660377358490566037735849056603773584905660377358515942060352020349012901512679883814097946912725893196034512495931587598400609808347079829169593704998390318169710426988062500677264726827306181122245429405314711553 := by
    refine prime_of_literal_certificate 5497008204009586337920817596891902887217328666421290458631720469639061309750971628048477955778617189977529188720398070057055371532447894059910204031244166194506 532 3 154566037735849056603773584905660377358490566037735849056603773584905660377358490566037735849056603773584905660377358490566037735849056603773584905660377358515942060352020349012901512679883814097946912725893196034512495931587598400609808347079829169593704998390318169710426988062500677264726827306181122245429405314711553 77283018867924528301886792452830188679245283018867924528301886792452830188679245283018867924528301886792452830188679245283018867924528301886792452830188679257971030176010174506450756339941907048973456362946598017256247965793799200304904173539914584796852499195159084855213494031250338632363413653090561122714702657355776
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 52 : ℕ).divisors.card = 53 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_53 : (53 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 53)]
  have hb : (5 ^ 52 * (53 ^ 4) : ℕ) = 17520387363134659608476795256137847900390625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (17520387363134659608476795256137847900390625 : ℕ).divisors.card = 265 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 52 : ℕ).Coprime (53 ^ 4)), h_5, h_53]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1325) (p := 5) (m := 265) (b := 17520387363134659608476795256137847900390625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1375 : ∃ W, Candidate 1375 W := by
  have hq : Nat.Prime 1053203409360035876343948548065986059967522909371632601405760037601825496687416442023852243746549069440475766211239412475289477906320839931452785754931152211903374618541397506837587683390692334124293781890827134625338678811213962634967191841484207173008363593165354034372995353978610394624219079877874421953843732167624311606410739713 := by
    refine prime_of_literal_certificate 17860543007984416919426314463694116230514275535790822357326637891652538822372489205586069388419405999870387808677768983580501381999100704547749952293054342372919527893 553 5 1053203409360035876343948548065986059967522909371632601405760037601825496687416442023852243746549069440475766211239412475289477906320839931452785754931152211903374618541397506837587683390692334124293781890827134625338678811213962634967191841484207173008363593165354034372995353978610394624219079877874421953843732167624311606410739713 526601704680017938171974274032993029983761454685816300702880018800912748343708221011926121873274534720237883105619706237644738953160419965726392877465576105951687309270698753418793841695346167062146890945413567312669339405606981317483595920742103586504181796582677017186497676989305197312109539938937210976921866083812155803205369856
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 54 : ℕ).divisors.card = 55 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_11 : (11 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have hb : (5 ^ 54 * (11 ^ 4) : ℕ) = 812738765176845845417119562625885009765625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (812738765176845845417119562625885009765625 : ℕ).divisors.card = 275 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 54 : ℕ).Coprime (11 ^ 4)), h_5, h_11]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1375) (p := 5) (m := 275) (b := 812738765176845845417119562625885009765625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1445 : ∃ W, Candidate 1445 W := by
  have hq : Nat.Prime 191568587540857987811448617712910525496581698016067815279989463727685252810670370326025789921097688006609116270159600579494977311095413129632068581554339627159636498605141221972517818340045799292107637159670826934390540217725308621800816057110582106884195689449230157242859348100955292071587051824823036454265072301434479491910383017975218822598199607297 := by
    refine prime_of_literal_certificate 189097961326352191113920803480464776113722705306163328362771685328335830870140524361545322956581844818741813705464561986133252774857231394410504092265280152991574876374688337166 587 5 191568587540857987811448617712910525496581698016067815279989463727685252810670370326025789921097688006609116270159600579494977311095413129632068581554339627159636498605141221972517818340045799292107637159670826934390540217725308621800816057110582106884195689449230157242859348100955292071587051824823036454265072301434479491910383017975218822598199607297 95784293770428993905724308856455262748290849008033907639994731863842626405335185163012894960548844003304558135079800289747488655547706564816034290777169813579818249302570610986258909170022899646053818579835413467195270108862654310900408028555291053442097844724615078621429674050477646035793525912411518227132536150717239745955191508987609411299099803648
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_17 : (17 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have hb : (5 ^ 16 * (17 ^ 16) : ℕ) = 7425108623606394726715087890625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (7425108623606394726715087890625 : ℕ).divisors.card = 289 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 16 : ℕ).Coprime (17 ^ 16)), h_5, h_17]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1445) (p := 5) (m := 289) (b := 7425108623606394726715087890625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1475 : ∃ W, Candidate 1475 W := by
  have hq : Nat.Prime 392719915354589648806218102668672768123483118748744359846215607241358659781748503805504226481764059791363845027919780922989296846424719974440021806923480485794478646755190705625821861234884844045731105463268274563526755625660113304468142810815962880959583230375560810245578466119231698095844364040928716134373722329006882652945399353304930591957796119379969 := by
    refine prime_of_literal_certificate 12114221125562224071577056383869666871060858416363342746687815791515996956279373389187733296015226480392119234050906405566744328899117382378019562379286242078111868732865816181904 592 3 392719915354589648806218102668672768123483118748744359846215607241358659781748503805504226481764059791363845027919780922989296846424719974440021806923480485794478646755190705625821861234884844045731105463268274563526755625660113304468142810815962880959583230375560810245578466119231698095844364040928716134373722329006882652945399353304930591957796119379969 196359957677294824403109051334336384061741559374372179923107803620679329890874251902752113240882029895681922513959890461494648423212359987220010903461740242897239323377595352812910930617442422022865552731634137281763377812830056652234071405407981440479791615187780405122789233059615849047922182020464358067186861164503441326472699676652465295978898059689984
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 58 : ℕ).divisors.card = 59 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_59 : (59 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 59)]
  have hb : (5 ^ 58 * (59 ^ 4) : ℕ) = 420405411871715983807007432915270328521728515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (420405411871715983807007432915270328521728515625 : ℕ).divisors.card = 295 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 58 : ℕ).Coprime (59 ^ 4)), h_5, h_59]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1475) (p := 5) (m := 295) (b := 420405411871715983807007432915270328521728515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1525 : ∃ W, Candidate 1525 W := by
  have hq : Nat.Prime 537180327868852459016393442622950819672131147540983606557377049180327868852459016393442622950819672131147540983606557377049180327868852459016393442622950819672131147540983606557377052861025528772739091785612395037849162708113693044165719077512668081706256029569754809769176741698833415159055607117344774790980230125338952531345807844455131755892769244180660621376749569 := by
    refine prime_of_literal_certificate 15802753213789404050759016621065632370039376750884576864460983456779041658100072376889715394724033304289405720188934507920397553999954797255779041017714667306377798861834761430663616404 612 31 537180327868852459016393442622950819672131147540983606557377049180327868852459016393442622950819672131147540983606557377049180327868852459016393442622950819672131147540983606557377052861025528772739091785612395037849162708113693044165719077512668081706256029569754809769176741698833415159055607117344774790980230125338952531345807844455131755892769244180660621376749569 268590163934426229508196721311475409836065573770491803278688524590163934426229508196721311475409836065573770491803278688524590163934426229508196721311475409836065573770491803278688526430512764386369545892806197518924581354056846522082859538756334040853128014784877404884588370849416707579527803558672387395490115062669476265672903922227565877946384622090330310688374784
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 60 : ℕ).divisors.card = 61 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_61 : (61 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 61)]
  have hb : (5 ^ 60 * (61 ^ 4) : ℕ) = 12009352713671095358449747436679899692535400390625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (12009352713671095358449747436679899692535400390625 : ℕ).divisors.card = 305 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 60 : ℕ).Coprime (61 ^ 4)), h_5, h_61]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1525) (p := 5) (m := 305) (b := 12009352713671095358449747436679899692535400390625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1625 : ∃ W, Candidate 1625 W := by
  have hq : Nat.Prime 5041230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230784248832142684985950333500245694312503930743717955659217839051041651525401236127331500117319957475292055547948261737274337828055990254492195871171578491543745324293130666131273646555988158391873699841 := by
    refine prime_of_literal_certificate 33720143830898508303887586263709551271243211109600563434963147821394073097162072896525339871780069802706039911527988561029753985027171250805290985579372482778162721303135481225598127262961035905005 654 3 5041230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230769230784248832142684985950333500245694312503930743717955659217839051041651525401236127331500117319957475292055547948261737274337828055990254492195871171578491543745324293130666131273646555988158391873699841 2520615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615384615392124416071342492975166750122847156251965371858977829608919525520825762700618063665750058659978737646027773974130868637168914027995127246097935585789245771872662146565333065636823277994079195936849920
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 64 : ℕ).divisors.card = 65 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_13 : (13 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have hb : (5 ^ 64 * (13 ^ 4) : ℕ) = 15482949124179246069843429722823202610015869140625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (15482949124179246069843429722823202610015869140625 : ℕ).divisors.card = 325 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 64 : ℕ).Coprime (13 ^ 4)), h_5, h_13]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1625) (p := 5) (m := 325) (b := 15482949124179246069843429722823202610015869140625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1675 : ∃ W, Candidate 1675 W := by
  have hq : Nat.Prime 1383311940651987419675633913877713033987194269025427894383684825506875279231233535792522349995467434488983095919239825340678717250093043492057390245282707382798462099018283679505135903821545503360024082243664029743815796539308757128160845252128710617775725339399870906452403432922648448861205874014417080401137964923907337978177812559143542250223190071576595684698314307667970267476733106307180306257412097 := by
    refine prime_of_literal_certificate 17648306932044117752830001167070784950942257166115467781524695745751152023045182491258930860776064146756111919005289562238445273999737902443723320179577066145048652633779288977656741242860638016367925944 673 3 1383311940651987419675633913877713033987194269025427894383684825506875279231233535792522349995467434488983095919239825340678717250093043492057390245282707382798462099018283679505135903821545503360024082243664029743815796539308757128160845252128710617775725339399870906452403432922648448861205874014417080401137964923907337978177812559143542250223190071576595684698314307667970267476733106307180306257412097 691655970325993709837816956938856516993597134512713947191842412753437639615616767896261174997733717244491547959619912670339358625046521746028695122641353691399231049509141839752567951910772751680012041121832014871907898269654378564080422626064355308887862669699935453226201716461324224430602937007208540200568982461953668989088906279571771125111595035788297842349157153833985133738366553153590153128706048
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 66 : ℕ).divisors.card = 67 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_67 : (67 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 67)]
  have hb : (5 ^ 66 * (67 ^ 4) : ℕ) = 273098614577728382446508703651488758623600006103515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (273098614577728382446508703651488758623600006103515625 : ℕ).divisors.card = 335 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 66 : ℕ).Coprime (67 ^ 4)), h_5, h_67]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1675) (p := 5) (m := 335) (b := 273098614577728382446508703651488758623600006103515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1715 : ∃ W, Candidate 1715 W := by
  have hq : Nat.Prime 2043471162524424015528653322695688898695617601868946398400334353398455254641612054864820566087813775630091914355202023851025553264004896234569681763949601079321210258481516198625983485943205640243360007871799629694380354784358476913681103191562202694018327813143362310010022233942648623138389383986607668366068637760613740093624749352372029408657915439051119391506228668043771588486006937640479992615349464127338708993 := by
    refine prime_of_literal_certificate 24862885075472309456756638058567341993348074953074925151966383346543814884831976796420790737364179896445065367520564938364899272595331278050498836703512901419175418642657959243552259350472867749630249889314488 693 5 2043471162524424015528653322695688898695617601868946398400334353398455254641612054864820566087813775630091914355202023851025553264004896234569681763949601079321210258481516198625983485943205640243360007871799629694380354784358476913681103191562202694018327813143362310010022233942648623138389383986607668366068637760613740093624749352372029408657915439051119391506228668043771588486006937640479992615349464127338708993 1021735581262212007764326661347844449347808800934473199200167176699227627320806027432410283043906887815045957177601011925512776632002448117284840881974800539660605129240758099312991742971602820121680003935899814847190177392179238456840551595781101347009163906571681155005011116971324311569194691993303834183034318880306870046812374676186014704328957719525559695753114334021885794243003468820239996307674732063669354496
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_7 : (7 ^ 48 : ℕ).divisors.card = 49 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have hb : (5 ^ 6 * (7 ^ 48) : ℕ) = 573490128395220710019222047375525940450015625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (573490128395220710019222047375525940450015625 : ℕ).divisors.card = 343 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 6 : ℕ).Coprime (7 ^ 48)), h_5, h_7]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1715) (p := 5) (m := 343) (b := 573490128395220710019222047375525940450015625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1775 : ∃ W, Candidate 1775 W := by
  have hq : Nat.Prime 2610757747146004425866689358586106289496958197878976589400193896027060386154722447833774576047783608753855420467297698530295043824119265182192821026308208299929491848851408634558988888902635175355538362397186543640385274878131158916418292543199473398375090248208211084096731614696537717465194991414232009062940934145756782326191372056768465410457710091092560340631958945625735731905809929122988910145126742755759945542711226925057 := by
    refine prime_of_literal_certificate 30293515226678591189587756807380073866999871213554985660206450862392293358374835340477823366494557718004101115411158150147837514914433879510153325715644555823204881869052676399521085310064496274711518510158476147784 713 5 2610757747146004425866689358586106289496958197878976589400193896027060386154722447833774576047783608753855420467297698530295043824119265182192821026308208299929491848851408634558988888902635175355538362397186543640385274878131158916418292543199473398375090248208211084096731614696537717465194991414232009062940934145756782326191372056768465410457710091092560340631958945625735731905809929122988910145126742755759945542711226925057 1305378873573002212933344679293053144748479098939488294700096948013530193077361223916887288023891804376927710233648849265147521912059632591096410513154104149964745924425704317279494444451317587677769181198593271820192637439065579458209146271599736699187545124104105542048365807348268858732597495707116004531470467072878391163095686028384232705228855045546280170315979472812867865952904964561494455072563371377879972771355613462528
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 70 : ℕ).divisors.card = 71 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_71 : (71 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 71)]
  have hb : (5 ^ 70 * (71 ^ 4) : ℕ) = 215245310521161060945960485923933447338640689849853515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (215245310521161060945960485923933447338640689849853515625 : ℕ).divisors.card = 355 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 70 : ℕ).Coprime (71 ^ 4)), h_5, h_71]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1775) (p := 5) (m := 355) (b := 215245310521161060945960485923933447338640689849853515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1805 : ∃ W, Candidate 1805 W := by
  have hq : Nat.Prime 12596322644364657673979482338823577311572868645833616225511823242246881757099695101817770092117403095829741710854380207756483598266243739360627073180244977493027433841208074120767475387622813741417967607473608007421506791188510455719981505454816229581963522816500634891322099083208346489877469014589716130553514207445350688416427027713593434175145673422827661457471377684038528337986079421230217248543358903100821796021634558286443570817662977 := by
    refine prime_of_literal_certificate 69694252293365997323792992529339753767969307668354576962815065102642898919712965858042155267751273339984066149373758762382576828027881468123154742619801914961265470851440928873661122547414890269763705785391573967224343682 734 5 12596322644364657673979482338823577311572868645833616225511823242246881757099695101817770092117403095829741710854380207756483598266243739360627073180244977493027433841208074120767475387622813741417967607473608007421506791188510455719981505454816229581963522816500634891322099083208346489877469014589716130553514207445350688416427027713593434175145673422827661457471377684038528337986079421230217248543358903100821796021634558286443570817662977 6298161322182328836989741169411788655786434322916808112755911621123440878549847550908885046058701547914870855427190103878241799133121869680313536590122488746513716920604037060383737693811406870708983803736804003710753395594255227859990752727408114790981761408250317445661049541604173244938734507294858065276757103722675344208213513856796717087572836711413830728735688842019264168993039710615108624271679451550410898010817279143221785408831488
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_19 : (19 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (5 ^ 18 * (19 ^ 18) : ℕ) = 397214318458218542224277496337890625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (397214318458218542224277496337890625 : ℕ).divisors.card = 361 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 18 : ℕ).Coprime (19 ^ 18)), h_5, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1805) (p := 5) (m := 361) (b := 397214318458218542224277496337890625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1825 : ∃ W, Candidate 1825 W := by
  have hq : Nat.Prime 3591013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369874075901658696125591313186371445909485760842318697231295600151323468955536513080895686814375274835108928958614827689979514125574277494567448779998402330474864422140971631264112380695115762218833154590889596239331182751252481 := by
    refine prime_of_literal_certificate 39737472874788463509234544013770181509877478327785523975147530700805961907320878612721095611418044483814200403987898916475024548753474478599749517233914476748695835082835045235252018662226330071899750973532485079295164470 733 7 3591013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369863013698630136986301369874075901658696125591313186371445909485760842318697231295600151323468955536513080895686814375274835108928958614827689979514125574277494567448779998402330474864422140971631264112380695115762218833154590889596239331182751252481 1795506849315068493150684931506849315068493150684931506849315068493150684931506849315068493150684931506849315068493150684931506849315068493150684931506849315068493150684931506849315068493150684931506849315068493150684937037950829348062795656593185722954742880421159348615647800075661734477768256540447843407187637417554464479307413844989757062787138747283724389999201165237432211070485815632056190347557881109416577295444798119665591375626240
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 72 : ℕ).divisors.card = 73 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_73 : (73 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 73)]
  have hb : (5 ^ 72 * (73 ^ 4) : ℕ) = 6013561442766977328810984460005784058012068271636962890625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (6013561442766977328810984460005784058012068271636962890625 : ℕ).divisors.card = 365 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 72 : ℕ).Coprime (73 ^ 4)), h_5, h_73]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1825) (p := 5) (m := 365) (b := 6013561442766977328810984460005784058012068271636962890625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1925 : ∃ W, Candidate 1925 W := by
  have hq : Nat.Prime 878082342575082158451551508951631472863154171546469806735394385030474576490634959074694252643133087656938869775770620512275427659403912209192571419320808881393629739531892977827947937062388568189361881800940199542989545422007557309832075986661872578464760892266195999502840788629019443062457899108093844851229266930185913181290166476961712015648986978188036362344221807025425669142316971752776463382720184476584534749478878445716795325411323901581316207351171581088434137071617 := by
    refine prime_of_literal_certificate 16855773331172641960089441360235292292458725035421848120318728411170982853925207421544096387650346630587639063905379279488822464905026006826097285510036242859001581707409660375321654053416484514362280832688289932649848404638613660626309098 792 3 878082342575082158451551508951631472863154171546469806735394385030474576490634959074694252643133087656938869775770620512275427659403912209192571419320808881393629739531892977827947937062388568189361881800940199542989545422007557309832075986661872578464760892266195999502840788629019443062457899108093844851229266930185913181290166476961712015648986978188036362344221807025425669142316971752776463382720184476584534749478878445716795325411323901581316207351171581088434137071617 439041171287541079225775754475815736431577085773234903367697192515237288245317479537347126321566543828469434887885310256137713829701956104596285709660404440696814869765946488913973968531194284094680940900470099771494772711003778654916037993330936289232380446133097999751420394314509721531228949554046922425614633465092956590645083238480856007824493489094018181172110903512712834571158485876388231691360092238292267374739439222858397662705661950790658103675585790544217068535808
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_7 : (7 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_11 : (11 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have hb : (5 ^ 10 * (7 ^ 6 * (11 ^ 4)) : ℕ) = 16821279384765625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (16821279384765625 : ℕ).divisors.card = 385 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 10 : ℕ).Coprime (7 ^ 6 * (11 ^ 4))), Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 6 : ℕ).Coprime (11 ^ 4)), h_5, h_7, h_11]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1925) (p := 5) (m := 385) (b := 16821279384765625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1975 : ∃ W, Candidate 1975 W := by
  have hq : Nat.Prime 9385508863157788062609364276436128939457419344273789258096899575590951261619508546642936450602158796026518220414082865602579651215821155844845078119892799457974375760427848762212061322130992275961682214187354156877860041711325564455417627676223168621851040184700387905217526221681859690483315470739642342319547465413120872952536362041449425213230685117992730021058900623258094514268483821244470130738564375700929618125047835537593948002554902843534969112575763598728804677189633 := by
    refine prime_of_literal_certificate 45041336764374208442189383554053833055067411733502527921534690274039763317873639475192762714872696764922373980852933545039904569826745277364643974252346871268600788670156040573991646367290526254255528543489504949240879800243863638963926849 794 3 9385508863157788062609364276436128939457419344273789258096899575590951261619508546642936450602158796026518220414082865602579651215821155844845078119892799457974375760427848762212061322130992275961682214187354156877860041711325564455417627676223168621851040184700387905217526221681859690483315470739642342319547465413120872952536362041449425213230685117992730021058900623258094514268483821244470130738564375700929618125047835537593948002554902843534969112575763598728804677189633 4692754431578894031304682138218064469728709672136894629048449787795475630809754273321468225301079398013259110207041432801289825607910577922422539059946399728987187880213924381106030661065496137980841107093677078438930020855662782227708813838111584310925520092350193952608763110840929845241657735369821171159773732706560436476268181020724712606615342558996365010529450311629047257134241910622235065369282187850464809062523917768796974001277451421767484556287881799364402338594816
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_5 : (5 ^ 78 : ℕ).divisors.card = 79 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 5)]
  have h_79 : (79 ^ 4 : ℕ).divisors.card = 5 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 79)]
  have hb : (5 ^ 78 * (79 ^ 4) : ℕ) = 128875007442280178925932132560916443253518082201480865478515625 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (128875007442280178925932132560916443253518082201480865478515625 : ℕ).divisors.card = 395 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (5 ^ 78 : ℕ).Coprime (79 ^ 4)), h_5, h_79]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1975) (p := 5) (m := 395) (b := 128875007442280178925932132560916443253518082201480865478515625) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_49 : ∃ W, Candidate 49 W := by
  have hq : Nat.Prime 14344193 := by
    refine prime_of_literal_certificate 1751 12 3 14344193 7172096
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have hb : (7 ^ 6 : ℕ) = 117649 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (117649 : ℕ).divisors.card = 7 := by
    rw [← hb, h_7]
  exact ⟨_, candidate_of_prime_power_window
    (n := 49) (p := 7) (m := 7) (b := 117649) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_343 : ∃ W, Candidate 343 W := by
  have hq : Nat.Prime 173466525557430343215664529768376879400399644131329 := by
    refine prime_of_literal_certificate 8968009179252541359096933 83 11 173466525557430343215664529768376879400399644131329 86733262778715171607832264884188439700199822065664
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 48 : ℕ).divisors.card = 49 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have hb : (7 ^ 48 : ℕ) = 36703368217294125441230211032033660188801 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (36703368217294125441230211032033660188801 : ℕ).divisors.card = 49 := by
    rw [← hb, h_7]
  exact ⟨_, candidate_of_prime_power_window
    (n := 343) (p := 7) (m := 49) (b := 36703368217294125441230211032033660188801) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_539 : ∃ W, Candidate 539 W := by
  have hq : Nat.Prime 1647317257407422464618309750005337923343851811122783936103095297466496031207106979823617 := by
    refine prime_of_literal_certificate 18467065144486323906415377951195583405898644 145 3 1647317257407422464618309750005337923343851811122783936103095297466496031207106979823617 823658628703711232309154875002668961671925905561391968051547648733248015603553489911808
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_11 : (11 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have hb : (7 ^ 10 * (11 ^ 6) : ℕ) = 500422134593689 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (500422134593689 : ℕ).divisors.card = 77 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 10 : ℕ).Coprime (11 ^ 6)), h_7, h_11]
  exact ⟨_, candidate_of_prime_power_window
    (n := 539) (p := 7) (m := 77) (b := 500422134593689) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_637 : ∃ W, Candidate 637 W := by
  have hq : Nat.Prime 15698587127158555729984301412872841444270015698587426547146497620574063161259506149200201329939738263553 := by
    refine prime_of_literal_certificate 2622414354486063232084513802150198075760593485189462 171 3 15698587127158555729984301412872841444270015698587426547146497620574063161259506149200201329939738263553 7849293563579277864992150706436420722135007849293713273573248810287031580629753074600100664969869131776
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_13 : (13 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have hb : (7 ^ 12 * (13 ^ 6) : ℕ) = 66809249633371609 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (66809249633371609 : ℕ).divisors.card = 91 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 12 : ℕ).Coprime (13 ^ 6)), h_7, h_13]
  exact ⟨_, candidate_of_prime_power_window
    (n := 637) (p := 7) (m := 91) (b := 66809249633371609) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_833 : ∃ W, Candidate 833 W := by
  have hq : Nat.Prime 1522730237939634210991714894962917408132972082727801505759022113564164490991589586153362556523164375844941360637850547651896866552938497 := by
    refine prime_of_literal_certificate 28240601822017059372104723960408108684646536242983240505639360831353 224 5 1522730237939634210991714894962917408132972082727801505759022113564164490991589586153362556523164375844941360637850547651896866552938497 761365118969817105495857447481458704066486041363900752879511056782082245495794793076681278261582187922470680318925273825948433276469248
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_17 : (17 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have hb : (7 ^ 16 * (17 ^ 6) : ℕ) = 802162154695953439969 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (802162154695953439969 : ℕ).divisors.card = 119 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 16 : ℕ).Coprime (17 ^ 6)), h_7, h_17]
  exact ⟨_, candidate_of_prime_power_window
    (n := 833) (p := 7) (m := 119) (b := 802162154695953439969) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_847 : ∃ W, Candidate 847 W := by
  have hq : Nat.Prime 717544419820375404971052228390017996788734674837624208686742194605806975901164049206289526883371996925285929357520677698855941494299164673 := by
    refine prime_of_literal_certificate 415862527404558394816306869270298063595495779392920867149568673422928 229 5 717544419820375404971052228390017996788734674837624208686742194605806975901164049206289526883371996925285929357520677698855941494299164673 358772209910187702485526114195008998394367337418812104343371097302903487950582024603144763441685998462642964678760338849427970747149582336
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_11 : (11 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have hb : (7 ^ 10 * (11 ^ 10) : ℕ) = 7326680472586200649 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (7326680472586200649 : ℕ).divisors.card = 121 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 10 : ℕ).Coprime (11 ^ 10)), h_7, h_11]
  exact ⟨_, candidate_of_prime_power_window
    (n := 847) (p := 7) (m := 121) (b := 7326680472586200649) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_931 : ∃ W, Candidate 931 W := by
  have hq : Nat.Prime 15344483658124904096977136719349393892895504066288169403099585698941230629040305964328131558211490622516223620561227436442817321876242601357630534320129 := by
    refine prime_of_literal_certificate 2120280756199341936568691572883326578761025100981747769838564608296723474968 251 17 15344483658124904096977136719349393892895504066288169403099585698941230629040305964328131558211490622516223620561227436442817321876242601357630534320129 7672241829062452048488568359674696946447752033144084701549792849470615314520152982164065779105745311258111810280613718221408660938121300678815267160064
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_19 : (19 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (7 ^ 18 * (19 ^ 6) : ℕ) = 76610152346076832310569 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (76610152346076832310569 : ℕ).divisors.card = 133 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 18 : ℕ).Coprime (19 ^ 6)), h_7, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 931) (p := 7) (m := 133) (b := 76610152346076832310569) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1127 : ∃ W, Candidate 1127 W := by
  have hq : Nat.Prime 1607851804035638607879450510209291673183883565613206558875986082627146326093290063836877237371049978950218916592196167737537593461476862832740741586348418974652949850736222912966033409 := by
    refine prime_of_literal_certificate 24665921201120357164209554031055375756228708517101385011240006042287027126658760275425500919 304 11 1607851804035638607879450510209291673183883565613206558875986082627146326093290063836877237371049978950218916592196167737537593461476862832740741586348418974652949850736222912966033409 803925902017819303939725255104645836591941782806603279437993041313573163046645031918438618685524989475109458296098083868768796730738431416370370793174209487326474925368111456483016704
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 22 : ℕ).divisors.card = 23 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_23 : (23 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 23)]
  have hb : (7 ^ 22 * (23 ^ 6) : ℕ) = 578793834757894826110090561 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (578793834757894826110090561 : ℕ).divisors.card = 161 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 22 : ℕ).Coprime (23 ^ 6)), h_7, h_23]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1127) (p := 7) (m := 161) (b := 578793834757894826110090561) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1183 : ∃ W, Candidate 1183 W := by
  have hq : Nat.Prime 12075836251660427484603308779132954957130781306605482429658253834078009902185726361550537374714123073059596910174449415128274153883409649228118374556465442696983448799225948008367906339212492801 := by
    refine prime_of_literal_certificate 2826757852126674512230316033002461399538113355146832095361161365692780628350440556386085676572650 320 7 12075836251660427484603308779132954957130781306605482429658253834078009902185726361550537374714123073059596910174449415128274153883409649228118374556465442696983448799225948008367906339212492801 6037918125830213742301654389566477478565390653302741214829126917039004951092863180775268687357061536529798455087224707564137076941704824614059187278232721348491724399612974004183953169606246400
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_13 : (13 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have hb : (7 ^ 12 * (13 ^ 12) : ℕ) = 322475487413604782665681 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (322475487413604782665681 : ℕ).divisors.card = 169 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 12 : ℕ).Coprime (13 ^ 12)), h_7, h_13]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1183) (p := 7) (m := 169) (b := 322475487413604782665681) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1421 : ∃ W, Candidate 1421 W := by
  have hq : Nat.Prime 1821704014424615171489032597774074309518685813256342406608260093616963817741166082179713124596421096944517815875926781017749505159291502532608156582220059245674632950135923630912315260154333467874170488247994193199076248309871935489 := by
    refine prime_of_literal_certificate 23116894167070508917676238104547822116999968940605893988241863943687586197718642687928464121130248961982350323608534 384 7 1821704014424615171489032597774074309518685813256342406608260093616963817741166082179713124596421096944517815875926781017749505159291502532608156582220059245674632950135923630912315260154333467874170488247994193199076248309871935489 910852007212307585744516298887037154759342906628171203304130046808481908870583041089856562298210548472258907937963390508874752579645751266304078291110029622837316475067961815456157630077166733937085244123997096599538124154935967744
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 28 : ℕ).divisors.card = 29 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_29 : (29 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 29)]
  have hb : (7 ^ 28 * (29 ^ 6) : ℕ) = 273610719282830088669631174776121 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (273610719282830088669631174776121 : ℕ).divisors.card = 203 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 28 : ℕ).Coprime (29 ^ 6)), h_7, h_29]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1421) (p := 7) (m := 203) (b := 273610719282830088669631174776121) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1519 : ∃ W, Candidate 1519 W := by
  have hq : Nat.Prime 19193231698773744426765345468573962078012809562835761597030423191565726262290865749102236587289858104438050965707452923801049501129442068103289332731194884438851795239411693826126871437515322174388256019742813162587004474265913967697778372144791553 := by
    refine prime_of_literal_certificate 1814637546301290253388496939792129132131385434513243967844568170235643265929492919646198261962252223676494693961537560053912 411 3 19193231698773744426765345468573962078012809562835761597030423191565726262290865749102236587289858104438050965707452923801049501129442068103289332731194884438851795239411693826126871437515322174388256019742813162587004474265913967697778372144791553 9596615849386872213382672734286981039006404781417880798515211595782863131145432874551118293644929052219025482853726461900524750564721034051644666365597442219425897619705846913063435718757661087194128009871406581293502237132956983848889186072395776
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 30 : ℕ).divisors.card = 31 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_31 : (31 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 31)]
  have hb : (7 ^ 30 * (31 ^ 6) : ℕ) = 20003747475300989091180654912119569 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (20003747475300989091180654912119569 : ℕ).divisors.card = 217 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 30 : ℕ).Coprime (31 ^ 6)), h_7, h_31]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1519) (p := 7) (m := 217) (b := 20003747475300989091180654912119569) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1813 : ∃ W, Candidate 1813 W := by
  have hq : Nat.Prime 22972593925173207615047324692115553066347378241231992645094328916545849966448526572284530278223382287165234746599654078680674741839732617384786124656371496047379368070823600497710268170018088147384116187634004007686161654759818812817718918048020916203324166424402899370318232940125068329052274689 := by
    refine prime_of_literal_certificate 3593206402351193523223140958516255895151643707870918951800810890185766302054822428380872982403920679463902538722301815279492023008053946525095119631 490 3 22972593925173207615047324692115553066347378241231992645094328916545849966448526572284530278223382287165234746599654078680674741839732617384786124656371496047379368070823600497710268170018088147384116187634004007686161654759818812817718918048020916203324166424402899370318232940125068329052274689 11486296962586603807523662346057776533173689120615996322547164458272924983224263286142265139111691143582617373299827039340337370919866308692393062328185748023689684035411800248855134085009044073692058093817002003843080827379909406408859459024010458101662083212201449685159116470062534164526137344
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 36 : ℕ).divisors.card = 37 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_37 : (37 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 37)]
  have hb : (7 ^ 36 * (37 ^ 6) : ℕ) = 6803615860782021220131976502402170400809 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (6803615860782021220131976502402170400809 : ℕ).divisors.card = 259 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 36 : ℕ).Coprime (37 ^ 6)), h_7, h_37]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1813) (p := 7) (m := 259) (b := 6803615860782021220131976502402170400809) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2009 : ∃ W, Candidate 2009 W := by
  have hq : Nat.Prime 2629637452379982079302237199375219262122542985785661015014412280482426615952902756755185695037143445066750455968155868664159520323719098904191228721209079013134826220847214167850232171672245124211907242062127949685790977276280692479420620450037888351402829085568037875158793022637953868833924079241250322489099366503873196851201 := by
    refine prime_of_literal_certificate 22832225215825210769529099186072034457677935841013345480223476548859429142441734312367346834313181428379369716389515805944775418214135176135656738085783131721664725 544 3 2629637452379982079302237199375219262122542985785661015014412280482426615952902756755185695037143445066750455968155868664159520323719098904191228721209079013134826220847214167850232171672245124211907242062127949685790977276280692479420620450037888351402829085568037875158793022637953868833924079241250322489099366503873196851201 1314818726189991039651118599687609631061271492892830507507206140241213307976451378377592847518571722533375227984077934332079760161859549452095614360604539506567413110423607083925116085836122562105953621031063974842895488638140346239710310225018944175701414542784018937579396511318976934416962039620625161244549683251936598425600
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 40 : ℕ).divisors.card = 41 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_41 : (41 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 41)]
  have hb : (7 ^ 40 * (41 ^ 6) : ℕ) = 30242991046517205850258078584254352599088241 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (30242991046517205850258078584254352599088241 : ℕ).divisors.card = 287 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 40 : ℕ).Coprime (41 ^ 6)), h_7, h_41]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2009) (p := 7) (m := 287) (b := 30242991046517205850258078584254352599088241) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2023 : ∃ W, Candidate 2023 W := by
  have hq : Nat.Prime 29188253063709289113250473226849482406718579004027097766154740639541176397219726674839459650798364657144419353022598794491483914217763083255611986412943193702571256318421966318159834826808615474522566461591250148217210984955528028199090125887032731434188153129863565585731286766007716928056264745460782062340941499972095873338310657 := by
    refine prime_of_literal_certificate 3959866020480007392045966367832804302463315408483140412677170858930090592269149494427395158002662387804826878016569533008635044027861562878177951567281119437269169297 550 5 29188253063709289113250473226849482406718579004027097766154740639541176397219726674839459650798364657144419353022598794491483914217763083255611986412943193702571256318421966318159834826808615474522566461591250148217210984955528028199090125887032731434188153129863565585731286766007716928056264745460782062340941499972095873338310657 14594126531854644556625236613424741203359289502013548883077370319770588198609863337419729825399182328572209676511299397245741957108881541627805993206471596851285628159210983159079917413404307737261283230795625074108605492477764014099545062943516365717094076564931782792865643383003858464028132372730391031170470749986047936669155328
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_17 : (17 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have hb : (7 ^ 16 * (17 ^ 16) : ℕ) = 1617154011038069297120003283646081 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (1617154011038069297120003283646081 : ℕ).divisors.card = 289 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 16 : ℕ).Coprime (17 ^ 16)), h_7, h_17]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2023) (p := 7) (m := 289) (b := 1617154011038069297120003283646081) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2107 : ∃ W, Candidate 2107 W := by
  have hq : Nat.Prime 28238736718651451221154518724527424035044949997527698600282065445587921885667624025731814627716449987545305170238777438909799516547179629343424803590408532345595035223451352617483696870545337041257737368867299790808232709187337676585284697733228579604539262199187942331843121684169459446526048157595824773975761399982218980367086201410989064193 := by
    refine prime_of_literal_certificate 3653572587982520928283497518620231407156479947162633682288298519736225894854368886253875328000282024865999657471796455638294416386569158245126556362595565018474555089397854 570 5 28238736718651451221154518724527424035044949997527698600282065445587921885667624025731814627716449987545305170238777438909799516547179629343424803590408532345595035223451352617483696870545337041257737368867299790808232709187337676585284697733228579604539262199187942331843121684169459446526048157595824773975761399982218980367086201410989064193 14119368359325725610577259362263712017522474998763849300141032722793960942833812012865907313858224993772652585119388719454899758273589814671712401795204266172797517611725676308741848435272668520628868684433649895404116354593668838292642348866614289802269631099593971165921560842084729723263024078797912386987880699991109490183543100705494532096
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 42 : ℕ).divisors.card = 43 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_43 : (43 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 43)]
  have hb : (7 ^ 42 * (43 ^ 6) : ℕ) = 1972097643181362249819067540908717752311613401 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (1972097643181362249819067540908717752311613401 : ℕ).divisors.card = 301 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 42 : ℕ).Coprime (43 ^ 6)), h_7, h_43]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2107) (p := 7) (m := 301) (b := 1972097643181362249819067540908717752311613401) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2303 : ∃ W, Candidate 2303 W := by
  have hq : Nat.Prime 3277055791719734506121329032656048320578245058273924061264161200601200342068966961305854513572124050083184458805300626602751985813753284348688157372935326429742482008945809554866007654056793924883232301256269413774741513428914863671648784756930370858633129462586931344970418600541832808372086414627006161519398668383845256341596368211665762160187738061492680925333397719482369 := by
    refine prime_of_literal_certificate 47072421619390533523238032600921335120298405668766190243872524458036375590731254379290362910802006923818028623085570895817842415399808187759646401931946615653937133665018482846051388303673 623 11 3277055791719734506121329032656048320578245058273924061264161200601200342068966961305854513572124050083184458805300626602751985813753284348688157372935326429742482008945809554866007654056793924883232301256269413774741513428914863671648784756930370858633129462586931344970418600541832808372086414627006161519398668383845256341596368211665762160187738061492680925333397719482369 1638527895859867253060664516328024160289122529136962030632080600300600171034483480652927256786062025041592229402650313301375992906876642174344078686467663214871241004472904777433003827028396962441616150628134706887370756714457431835824392378465185429316564731293465672485209300270916404186043207313503080759699334191922628170798184105832881080093869030746340462666698859741184
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 46 : ℕ).divisors.card = 47 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_47 : (47 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 47)]
  have hb : (7 ^ 46 * (47 ^ 6) : ℕ) = 8074153251301800813423624068865349794920423945521 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (8074153251301800813423624068865349794920423945521 : ℕ).divisors.card = 329 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 46 : ℕ).Coprime (47 ^ 6)), h_7, h_47]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2303) (p := 7) (m := 329) (b := 8074153251301800813423624068865349794920423945521) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2401 : ∃ W, Candidate 2401 W := by
  have hq : Nat.Prime 6751677959303367823912929812525477053538355723861708787896193427726470142738334714084707926247265112780316596500167122283796949135642594576125575892778648817477670908416898744504018024946508920640418915131548121151947418308712149472324283987387342385052629335537552898255469350389731478577770111776645760636535313487127738969982464679454748763354038273 := by
    refine prime_of_literal_certificate 53316822095962073040034811746605522787874637669477805341436405629923597898562897248415683384213237178078424133858348939918539814906180274599460686388244521648626956212894235271 584 5 6751677959303367823912929812525477053538355723861708787896193427726470142738334714084707926247265112780316596500167122283796949135642594576125575892778648817477670908416898744504018024946508920640418915131548121151947418308712149472324283987387342385052629335537552898255469350389731478577770111776645760636535313487127738969982464679454748763354038273 3375838979651683911956464906262738526769177861930854393948096713863235071369167357042353963123632556390158298250083561141898474567821297288062787946389324408738835454208449372252009012473254460320209457565774060575973709154356074736162141993693671192526314667768776449127734675194865739288885055888322880318267656743563869484991232339727374381677019136
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 342 : ℕ).divisors.card = 343 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have hb : (7 ^ 342 : ℕ) = 10556736581057644018856080280572971069803358687344495137585250936169667667748884601150415305840358417427561556759477741209600360322112329133695125823982458746525452612045778086836927222186622133545635142835940639425775758635606012981002736546513539875479340110713578446361915477339126796049 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (10556736581057644018856080280572971069803358687344495137585250936169667667748884601150415305840358417427561556759477741209600360322112329133695125823982458746525452612045778086836927222186622133545635142835940639425775758635606012981002736546513539875479340110713578446361915477339126796049 : ℕ).divisors.card = 343 := by
    rw [← hb, h_7]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2401) (p := 7) (m := 343) (b := 10556736581057644018856080280572971069803358687344495137585250936169667667748884601150415305840358417427561556759477741209600360322112329133695125823982458746525452612045778086836927222186622133545635142835940639425775758635606012981002736546513539875479340110713578446361915477339126796049) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2527 : ∃ W, Candidate 2527 W := by
  have hq : Nat.Prime 4250549489785291993622475545526147892768837691492567701689635927684551420384870254102099048854540670745210587098647177613886035117189774708125392910168462027928660477583239573295837819434107344226924935721295583845185305014328982295934155598190975635743219645092856776323715674067801515242419624235538145426190585312936301400273339605742257298611400826986797442587142568656103278034428239604274337431961134222540801 := by
    refine prime_of_literal_certificate 1654924039608527502780440963544435953262001843315805616608382817194012294510484648879172037999814495750490436570858441147506343513631342589298472797856183210299213530159133111603918734657348640755363742977150 688 3 4250549489785291993622475545526147892768837691492567701689635927684551420384870254102099048854540670745210587098647177613886035117189774708125392910168462027928660477583239573295837819434107344226924935721295583845185305014328982295934155598190975635743219645092856776323715674067801515242419624235538145426190585312936301400273339605742257298611400826986797442587142568656103278034428239604274337431961134222540801 2125274744892645996811237772763073946384418845746283850844817963842275710192435127051049524427270335372605293549323588806943017558594887354062696455084231013964330238791619786647918909717053672113462467860647791922592652507164491147967077799095487817871609822546428388161857837033900757621209812117769072713095292656468150700136669802871128649305700413493398721293571284328051639017214119802137168715980567111270400
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_19 : (19 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (7 ^ 18 * (19 ^ 18) : ℕ) = 169562393139503308362612398381410555609 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (169562393139503308362612398381410555609 : ℕ).divisors.card = 361 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 18 : ℕ).Coprime (19 ^ 18)), h_7, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2527) (p := 7) (m := 361) (b := 169562393139503308362612398381410555609) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2597 : ∃ W, Candidate 2597 W := by
  have hq : Nat.Prime 4151526205143598970018934354038659597498046300239202988663492626098555689413516096533023238218054726520476268567361979793243755613110629767879875917195696555199370739095769516946155249042253954966343904953704253008170495869271090870669963209798211963978917575998334232462334623824786236894797830197228563197513979425152918276978556017832594527104821065600998446864553066119445778253432690686383082970573269381774685304258561 := by
    refine prime_of_literal_certificate 49327696599074034767610411954469463145552169272803208853686708184832784182396636312324538299694731511587077614274908495249066392263498427819221678906934504468383248739575270987864355418505238558941455954378480535 703 19 4151526205143598970018934354038659597498046300239202988663492626098555689413516096533023238218054726520476268567361979793243755613110629767879875917195696555199370739095769516946155249042253954966343904953704253008170495869271090870669963209798211963978917575998334232462334623824786236894797830197228563197513979425152918276978556017832594527104821065600998446864553066119445778253432690686383082970573269381774685304258561 2075763102571799485009467177019329798749023150119601494331746313049277844706758048266511619109027363260238134283680989896621877806555314883939937958597848277599685369547884758473077624521126977483171952476852126504085247934635545435334981604899105981989458787999167116231167311912393118447398915098614281598756989712576459138489278008916297263552410532800499223432276533059722889126716345343191541485286634690887342652129280
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_7 : (7 ^ 52 : ℕ).divisors.card = 53 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 7)]
  have h_53 : (53 ^ 6 : ℕ).divisors.card = 7 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 53)]
  have hb : (7 ^ 52 * (53 ^ 6) : ℕ) = 1953229605472861822714656524876636069931521900924705929 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (1953229605472861822714656524876636069931521900924705929 : ℕ).divisors.card = 371 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (7 ^ 52 : ℕ).Coprime (53 ^ 6)), h_7, h_53]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2597) (p := 7) (m := 371) (b := 1953229605472861822714656524876636069931521900924705929) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_121 : ∃ W, Candidate 121 W := by
  have hq : Nat.Prime 90919403521 := by
    refine prime_of_literal_certificate 173415 18 13 90919403521 45459701760
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have hb : (11 ^ 10 : ℕ) = 25937424601 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (25937424601 : ℕ).divisors.card = 11 := by
    rw [← hb, h_11]
  exact ⟨_, candidate_of_prime_power_window
    (n := 121) (p := 11) (m := 11) (b := 25937424601) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1331 : ∃ W, Candidate 1331 W := by
  have hq : Nat.Prime 3186308177103568160036393756023623239731683984797573040730432841095125770144287410557126971085302546305586574227937427457 := by
    refine prime_of_literal_certificate 991422223304469456711765834671665278588742730160078076640853 200 5 3186308177103568160036393756023623239731683984797573040730432841095125770144287410557126971085302546305586574227937427457 1593154088551784080018196878011811619865841992398786520365216420547562885072143705278563485542651273152793287113968713728
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 120 : ℕ).divisors.card = 121 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have hb : (11 ^ 120 : ℕ) = 92709068817830061978520606494193845859707401497097037749844778027824097442147966967457359038488841338006006032592594389655201 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (92709068817830061978520606494193845859707401497097037749844778027824097442147966967457359038488841338006006032592594389655201 : ℕ).divisors.card = 121 := by
    rw [← hb, h_11]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1331) (p := 11) (m := 121) (b := 92709068817830061978520606494193845859707401497097037749844778027824097442147966967457359038488841338006006032592594389655201) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1573 : ∃ W, Candidate 1573 W := by
  have hq : Nat.Prime 68609685015822680601880332294263526168826399136296182714181669323265194800816948684219188047546965758640856362524369904765868042252397458451442641263394817 := by
    refine prime_of_literal_certificate 148131201077145581917240592845155197108620343792382284602243222764982015673614 257 3 68609685015822680601880332294263526168826399136296182714181669323265194800816948684219188047546965758640856362524369904765868042252397458451442641263394817 34304842507911340300940166147131763084413199568148091357090834661632597400408474342109594023773482879320428181262184952382934021126198729225721320631697408
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have h_13 : (13 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have hb : (11 ^ 12 * (13 ^ 10) : ℕ) = 432659002790862279847129 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (432659002790862279847129 : ℕ).divisors.card = 143 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (11 ^ 12 : ℕ).Coprime (13 ^ 10)), h_11, h_13]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1573) (p := 11) (m := 143) (b := 432659002790862279847129) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1859 : ∃ W, Candidate 1859 W := by
  have hq : Nat.Prime 1635297433096512437606084261290788521709758423070965857022184499161651352957758155920816279439807828345491281032847258263854717597439906448529441789243939762815711866336853398422290433 := by
    refine prime_of_literal_certificate 25086962320725735593079490274574189779943323585333239226835684528128738417968736602689886701 304 5 1635297433096512437606084261290788521709758423070965857022184499161651352957758155920816279439807828345491281032847258263854717597439906448529441789243939762815711866336853398422290433 817648716548256218803042130645394260854879211535482928511092249580825676478879077960408139719903914172745640516423629131927358798719953224264720894621969881407855933168426699211145216
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have h_13 : (13 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have hb : (11 ^ 12 * (13 ^ 12) : ℕ) = 73119371471655725294164801 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (73119371471655725294164801 : ℕ).divisors.card = 169 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (11 ^ 12 : ℕ).Coprime (13 ^ 12)), h_11, h_13]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1859) (p := 11) (m := 169) (b := 73119371471655725294164801) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2057 : ∃ W, Candidate 2057 W := by
  have hq : Nat.Prime 50503651835395462372062174768735054929063819229280599901561092611303382541386833668448968078354845823889498514390151527000692519366967429377879199064470812747879826274583330164443608009389842463285313537 := by
    refine prime_of_literal_certificate 180390741442396682542344983525241296407271326308859884122187850317147134748834855411935623430700116963 336 3 50503651835395462372062174768735054929063819229280599901561092611303382541386833668448968078354845823889498514390151527000692519366967429377879199064470812747879826274583330164443608009389842463285313537 25251825917697731186031087384367527464531909614640299950780546305651691270693416834224484039177422911944749257195075763500346259683483714688939599532235406373939913137291665082221804004694921231642656768
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have h_17 : (17 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have hb : (11 ^ 16 * (17 ^ 10) : ℕ) = 92634375132240737494561800289 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (92634375132240737494561800289 : ℕ).divisors.card = 187 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (11 ^ 16 : ℕ).Coprime (17 ^ 10)), h_11, h_17]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2057) (p := 11) (m := 187) (b := 92634375132240737494561800289) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2299 : ∃ W, Candidate 2299 W := by
  have hq : Nat.Prime 44334270399802375843935041392487015474849111731369236957783057680549279856942032118475890899927207483735166660089902677957710718557177173868337198857431004433781568597545604224285954886042586199825987904292659000641654878109697 := by
    refine prime_of_literal_certificate 144022783583389752579122076548337484087249458285704371547897174931459406390183465111335398910559560389622118715543 376 3 44334270399802375843935041392487015474849111731369236957783057680549279856942032118475890899927207483735166660089902677957710718557177173868337198857431004433781568597545604224285954886042586199825987904292659000641654878109697 22167135199901187921967520696243507737424555865684618478891528840274639928471016059237945449963603741867583330044951338978855359278588586934168599428715502216890784298772802112142977443021293099912993952146329500320827439054848
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have h_19 : (19 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (11 ^ 18 * (19 ^ 10) : ℕ) = 34088221436915805032899514033281 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (34088221436915805032899514033281 : ℕ).divisors.card = 209 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (11 ^ 18 : ℕ).Coprime (19 ^ 10)), h_11, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2299) (p := 11) (m := 209) (b := 34088221436915805032899514033281) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2783 : ∃ W, Candidate 2783 W := by
  have hq : Nat.Prime 35253988348051179755906890111676910679634118133274718390686233249108598118935271029527864652693336552226882586423376938451017567977933302344710774014748339610672261781048385055347637127407798461677744268768411835363827223645336811471710271100267776076364852374068607097765889 := by
    refine prime_of_literal_certificate 94732770407928624297327431066529339739045862466864049268798860031665446765400518642126114324215826065868877692452532035224046391417795704 456 3 35253988348051179755906890111676910679634118133274718390686233249108598118935271029527864652693336552226882586423376938451017567977933302344710774014748339610672261781048385055347637127407798461677744268768411835363827223645336811471710271100267776076364852374068607097765889 17626994174025589877953445055838455339817059066637359195343116624554299059467635514763932326346668276113441293211688469225508783988966651172355387007374169805336130890524192527673818563703899230838872134384205917681913611822668405735855135550133888038182426187034303548882944
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 22 : ℕ).divisors.card = 23 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have h_23 : (23 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 23)]
  have hb : (11 ^ 22 * (23 ^ 10) : ℕ) = 3372231910295776622747292775130918329 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (3372231910295776622747292775130918329 : ℕ).divisors.card = 253 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (11 ^ 22 : ℕ).Coprime (23 ^ 10)), h_11, h_23]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2783) (p := 11) (m := 253) (b := 3372231910295776622747292775130918329) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_3179 : ∃ W, Candidate 3179 W := by
  have hq : Nat.Prime 146235707142809356497252194352974521360171894979573399925853862556489667096580726472672353392171845131417214275394961499061926248693449921732553695180636789006148585729642078466775761602716789338965399260982579941689140063437867097253670833781680962116079712638344096144420625217757343911165024677724817810480168961 := by
    refine prime_of_literal_certificate 10651130184951953437610046352704214310684223550582695898783812621298408818246489788211765237188773106041918419862682706183248720420918206928612187199547415490 521 3 146235707142809356497252194352974521360171894979573399925853862556489667096580726472672353392171845131417214275394961499061926248693449921732553695180636789006148585729642078466775761602716789338965399260982579941689140063437867097253670833781680962116079712638344096144420625217757343911165024677724817810480168961 73117853571404678248626097176487260680085947489786699962926931278244833548290363236336176696085922565708607137697480749530963124346724960866276847590318394503074292864821039233387880801358394669482699630491289970844570031718933548626835416890840481058039856319172048072210312608878671955582512338862408905240084480
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have h_17 : (17 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have hb : (11 ^ 16 * (17 ^ 16) : ℕ) = 2235968621526344925885872579239957441 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (2235968621526344925885872579239957441 : ℕ).divisors.card = 289 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (11 ^ 16 : ℕ).Coprime (17 ^ 16)), h_11, h_17]
  exact ⟨_, candidate_of_prime_power_window
    (n := 3179) (p := 11) (m := 289) (b := 2235968621526344925885872579239957441) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_3509 : ∃ W, Candidate 3509 W := by
  have hq : Nat.Prime 26405991774176963668801435312139601693483796955987946777362949715687658848962338879343007119078901009121259139233054160822310460636670029682292723554016044854401701812635134507867354500894857663726317571219793221237123451188670465664502473364369828512822467629627668367093390430808509300360842746189013920035395503401078179701931175657260934234113 := by
    refine prime_of_literal_certificate 106764035544770795798668189295143201454317054772933511955853928547687236402713841454338387494455591861874508774262528348538717153065418783436726375038898460879466794807281442 575 3 26405991774176963668801435312139601693483796955987946777362949715687658848962338879343007119078901009121259139233054160822310460636670029682292723554016044854401701812635134507867354500894857663726317571219793221237123451188670465664502473364369828512822467629627668367093390430808509300360842746189013920035395503401078179701931175657260934234113 13202995887088481834400717656069800846741898477993973388681474857843829424481169439671503559539450504560629569616527080411155230318335014841146361777008022427200850906317567253933677250447428831863158785609896610618561725594335232832251236682184914256411233814813834183546695215404254650180421373094506960017697751700539089850965587828630467117056
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 28 : ℕ).divisors.card = 29 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have h_29 : (29 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 29)]
  have hb : (11 ^ 28 * (29 ^ 10) : ℕ) = 60670163233764053097717291227192589986180281 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (60670163233764053097717291227192589986180281 : ℕ).divisors.card = 319 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (11 ^ 28 : ℕ).Coprime (29 ^ 10)), h_11, h_29]
  exact ⟨_, candidate_of_prime_power_window
    (n := 3509) (p := 11) (m := 319) (b := 60670163233764053097717291227192589986180281) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_3751 : ∃ W, Candidate 3751 W := by
  have hq : Nat.Prime 24235961319405734228448171396718450837352463585468117592884321756622476430527616877923462834153316691306560674729163132255640919997091684641671311892586219432393785899517704369743825946664933194781441866985330319598058172235935099247858444739897737507649144938994379848599568297046262512884325657639893486282716357461939351489220085765498284291992487332240934788187291649 := by
    refine prime_of_literal_certificate 89121589101411414199819487749249234606885257714934056907382551071386432843622332128472002551191984712876517889826196695923871760713519222374118786540973616057920418310954300613357149018 615 17 24235961319405734228448171396718450837352463585468117592884321756622476430527616877923462834153316691306560674729163132255640919997091684641671311892586219432393785899517704369743825946664933194781441866985330319598058172235935099247858444739897737507649144938994379848599568297046262512884325657639893486282716357461939351489220085765498284291992487332240934788187291649 12117980659702867114224085698359225418676231792734058796442160878311238215263808438961731417076658345653280337364581566127820459998545842320835655946293109716196892949758852184871912973332466597390720933492665159799029086117967549623929222369948868753824572469497189924299784148523131256442162828819946743141358178730969675744610042882749142145996243666120467394093645824
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 30 : ℕ).divisors.card = 31 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have h_31 : (31 ^ 10 : ℕ).divisors.card = 11 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 31)]
  have hb : (11 ^ 30 * (31 ^ 10) : ℕ) = 14302023690486268353934265495388072895617774601 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (14302023690486268353934265495388072895617774601 : ℕ).divisors.card = 341 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (11 ^ 30 : ℕ).Coprime (31 ^ 10)), h_11, h_31]
  exact ⟨_, candidate_of_prime_power_window
    (n := 3751) (p := 11) (m := 341) (b := 14302023690486268353934265495388072895617774601) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_3971 : ∃ W, Candidate 3971 W := by
  have hq : Nat.Prime 666402603342684689162405158491239957906902557253841761272437682545088788291518021828330422807556733252528077478681728770204247841965810131922995580763513208653570192443781667349268513827851513481510101537235444515685686677936954979451375853767857563423208785319169170016032453355996282190550762011259958970569911178252256051125462033484034488515113633218431594765655522006047838055304299282433 := by
    refine prime_of_literal_certificate 17829925002563900879303043965229470909196249420974331296953537033269311658716886193679509163418480055310748167158409223255247617219331988125273538288647590198944665732535551779830126195433110395071 652 5 666402603342684689162405158491239957906902557253841761272437682545088788291518021828330422807556733252528077478681728770204247841965810131922995580763513208653570192443781667349268513827851513481510101537235444515685686677936954979451375853767857563423208785319169170016032453355996282190550762011259958970569911178252256051125462033484034488515113633218431594765655522006047838055304299282433 333201301671342344581202579245619978953451278626920880636218841272544394145759010914165211403778366626264038739340864385102123920982905065961497790381756604326785096221890833674634256913925756740755050768617722257842843338968477489725687926883928781711604392659584585008016226677998141095275381005629979485284955589126128025562731016742017244257556816609215797382827761003023919027652149641216
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_11 : (11 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 11)]
  have h_19 : (19 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (11 ^ 18 * (19 ^ 18) : ℕ) = 578939457729427179385513975602492035567521 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (578939457729427179385513975602492035567521 : ℕ).divisors.card = 361 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (11 ^ 18 : ℕ).Coprime (19 ^ 18)), h_11, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 3971) (p := 11) (m := 361) (b := 578939457729427179385513975602492035567521) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_169 : ∃ W, Candidate 169 W := by
  have hq : Nat.Prime 7692500336641 := by
    refine prime_of_literal_certificate 1834035 21 11 7692500336641 3846250168320
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_13 : (13 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have hb : (13 ^ 12 : ℕ) = 23298085122481 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (23298085122481 : ℕ).divisors.card = 13 := by
    rw [← hb, h_13]
  exact ⟨_, candidate_of_prime_power_window
    (n := 169) (p := 13) (m := 13) (b := 23298085122481) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2197 : ∃ W, Candidate 2197 W := by
  have hq : Nat.Prime 253976227325393789593181781189855311588030278953104935194343175036054612663658875984389706007937923439489348201219732490544190267484279522421250337171138115152545579009 := by
    refine prime_of_literal_certificate 261471451302657638588393747696919383613473076031374275531034318340611411595319905341 278 7 253976227325393789593181781189855311588030278953104935194343175036054612663658875984389706007937923439489348201219732490544190267484279522421250337171138115152545579009 126988113662696894796590890594927655794015139476552467597171587518027306331829437992194853003968961719744674100609866245272095133742139761210625168585569057576272789504
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_13 : (13 ^ 168 : ℕ).divisors.card = 169 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have hb : (13 ^ 168 : ℕ) = 13882995648971427331025903931877308650968871447347235605211358157252148521662318010676080723019759153821504891380035198120846540184346538628161904387790998345046721749399293824585785449121 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (13882995648971427331025903931877308650968871447347235605211358157252148521662318010676080723019759153821504891380035198120846540184346538628161904387790998345046721749399293824585785449121 : ℕ).divisors.card = 169 := by
    rw [← hb, h_13]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2197) (p := 13) (m := 169) (b := 13882995648971427331025903931877308650968871447347235605211358157252148521662318010676080723019759153821504891380035198120846540184346538628161904387790998345046721749399293824585785449121) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2873 : ∃ W, Candidate 2873 W := by
  have hq : Nat.Prime 414597433065239351879280701165651170317687059612144720962502971544916767175020830374277488840210289879767300984974842812658561801657190113031316891099196910042398668980013901891604477126849320204327117190501152381349332201247757022789633 := by
    refine prime_of_literal_certificate 10275626670116654875699592305946338257307457668738068068669412398541255566499599883640720877898666646224692255690035698 393 5 414597433065239351879280701165651170317687059612144720962502971544916767175020830374277488840210289879767300984974842812658561801657190113031316891099196910042398668980013901891604477126849320204327117190501152381349332201247757022789633 207298716532619675939640350582825585158843529806072360481251485772458383587510415187138744420105144939883650492487421406329280900828595056515658445549598455021199334490006950945802238563424660102163558595250576190674666100623878511394816
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_13 : (13 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have h_17 : (17 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have hb : (13 ^ 16 * (17 ^ 12) : ℕ) = 387686513532145767279260900448001 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (387686513532145767279260900448001 : ℕ).divisors.card = 221 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (13 ^ 16 : ℕ).Coprime (17 ^ 12)), h_13, h_17]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2873) (p := 13) (m := 221) (b := 387686513532145767279260900448001) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_3211 : ∃ W, Candidate 3211 W := by
  have hq : Nat.Prime 3550842183429268075789626364268933288931813487749643024906475917936970487770275186297724801595763301180945689499651116486067120676238340531529675624336849058038017543408206117974833295186099640306774095165855579877315391030591767094080397854597555526650234446807041 := by
    refine prime_of_literal_certificate 1250642774762498765223499221948626342943445858703758081899398689764468857716666686670734421734935749804925728344920633363403904920415 439 3 3550842183429268075789626364268933288931813487749643024906475917936970487770275186297724801595763301180945689499651116486067120676238340531529675624336849058038017543408206117974833295186099640306774095165855579877315391030591767094080397854597555526650234446807041 1775421091714634037894813182134466644465906743874821512453237958968485243885137593148862400797881650590472844749825558243033560338119170265764837812168424529019008771704103058987416647593049820153387047582927789938657695515295883547040198927298777763325117223403520
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_13 : (13 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have h_19 : (19 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (13 ^ 18 * (19 ^ 12) : ℕ) = 248899229936423776644112244637807769 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (248899229936423776644112244637807769 : ℕ).divisors.card = 247 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (13 ^ 18 : ℕ).Coprime (19 ^ 12)), h_13, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 3211) (p := 13) (m := 247) (b := 248899229936423776644112244637807769) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_3757 : ∃ W, Candidate 3757 W := by
  have hq : Nat.Prime 7484169850364393468908792898701895056125312415601046294028341689764875598105755317858147977041126061935069401006400496998407871791879610451235243810880144988453371938199640016035434910109579109657977701235971522075286339750476842023487397387258558935344694574586218235472421709705575529644842231228825899892737 := by
    refine prime_of_literal_certificate 69774361042741640341563398276877570241461318780061203686959362132235259607739707904526224354583632945651373068988516820160307047814136217927738479125096027 514 3 7484169850364393468908792898701895056125312415601046294028341689764875598105755317858147977041126061935069401006400496998407871791879610451235243810880144988453371938199640016035434910109579109657977701235971522075286339750476842023487397387258558935344694574586218235472421709705575529644842231228825899892737 3742084925182196734454396449350947528062656207800523147014170844882437799052877658929073988520563030967534700503200248499203935895939805225617621905440072494226685969099820008017717455054789554828988850617985761037643169875238421011743698693629279467672347287293109117736210854852787764822421115614412949946368
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_13 : (13 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have h_17 : (17 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have hb : (13 ^ 16 * (17 ^ 16) : ℕ) = 32379965296718346628931149666317491521 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (32379965296718346628931149666317491521 : ℕ).divisors.card = 289 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (13 ^ 16 : ℕ).Coprime (17 ^ 16)), h_13, h_17]
  exact ⟨_, candidate_of_prime_power_window
    (n := 3757) (p := 13) (m := 289) (b := 32379965296718346628931149666317491521) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_3887 : ∃ W, Candidate 3887 W := by
  have hq : Nat.Prime 268767046031200722448862817994257624501899201306664928403539592134570367152871435478406661802396290151977019364189959625781373005298904330555247916329799700729398679030113513359268874464346173256841512974516612505939061491908159257522497412060655285966109358113456984338680783758413804183839567556021010524703591487242241 := by
    refine prime_of_literal_certificate 9558468850225759601911636740843078383395070873859429204209533091741139055775418701526614380238458532743838097455578249472123699678798564732795937638054613693095 532 3 268767046031200722448862817994257624501899201306664928403539592134570367152871435478406661802396290151977019364189959625781373005298904330555247916329799700729398679030113513359268874464346173256841512974516612505939061491908159257522497412060655285966109358113456984338680783758413804183839567556021010524703591487242241 134383523015600361224431408997128812250949600653332464201769796067285183576435717739203330901198145075988509682094979812890686502649452165277623958164899850364699339515056756679634437232173086628420756487258306252969530745954079628761248706030327642983054679056728492169340391879206902091919783778010505262351795743621120
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_13 : (13 ^ 22 : ℕ).divisors.card = 23 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have h_23 : (23 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 23)]
  have hb : (13 ^ 22 * (23 ^ 12) : ℕ) = 70386242746542201658340528502831310895449 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (70386242746542201658340528502831310895449 : ℕ).divisors.card = 299 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (13 ^ 22 : ℕ).Coprime (23 ^ 12)), h_13, h_23]
  exact ⟨_, candidate_of_prime_power_window
    (n := 3887) (p := 13) (m := 299) (b := 70386242746542201658340528502831310895449) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_4693 : ∃ W, Candidate 4693 W := by
  have hq : Nat.Prime 2576051671966711629467519052783692135577075549885234098588680602097855835440073394146324098801627861938550563563921112942132123935223786001405512768713572269043739574672738451976531896953262547418968430785354241636727022039443496308428226376890691969272375410067005959976244622756504275654729764943459290859118717614486546366297972193846883931524310765667748311652708631589232051534954497 := by
    refine prime_of_literal_certificate 35288838363408540192865374833623709644589144250573843788431201069315797099043766953766879256253794433682599220306132508724666009900622024603518280232852955110275098249665806316493288952461246381 643 3 2576051671966711629467519052783692135577075549885234098588680602097855835440073394146324098801627861938550563563921112942132123935223786001405512768713572269043739574672738451976531896953262547418968430785354241636727022039443496308428226376890691969272375410067005959976244622756504275654729764943459290859118717614486546366297972193846883931524310765667748311652708631589232051534954497 1288025835983355814733759526391846067788537774942617049294340301048927917720036697073162049400813930969275281781960556471066061967611893000702756384356786134521869787336369225988265948476631273709484215392677120818363511019721748154214113188445345984636187705033502979988122311378252137827364882471729645429559358807243273183148986096923441965762155382833874155826354315794616025767477248
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_13 : (13 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have h_19 : (19 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (13 ^ 18 * (19 ^ 18) : ℕ) = 11709683552580630561569484011873192401249489 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (11709683552580630561569484011873192401249489 : ℕ).divisors.card = 361 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (13 ^ 18 : ℕ).Coprime (19 ^ 18)), h_13, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 4693) (p := 13) (m := 361) (b := 11709683552580630561569484011873192401249489) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_4901 : ∃ W, Candidate 4901 W := by
  have hq : Nat.Prime 186953749658065490237341430233848007835561804069136876826592851890280770344173849240390379583118698354271727234604027926117004989032148623090123316772808111560724871963486882249918989789272879862487931480646595477522948109435955500132677337158466260812466985518418108318818040221023826220349262394622290015946449098372257236091908627153479609722899991878292467496898796925804967641166307069218227369279489 := by
    refine prime_of_literal_certificate 9540630884764820210327509217718858024687531467279806146550226290772243918740262989120040674395690071511749548330239450950851249959632972221757998129474551968260575251740848281148787570059159477195238653 671 7 186953749658065490237341430233848007835561804069136876826592851890280770344173849240390379583118698354271727234604027926117004989032148623090123316772808111560724871963486882249918989789272879862487931480646595477522948109435955500132677337158466260812466985518418108318818040221023826220349262394622290015946449098372257236091908627153479609722899991878292467496898796925804967641166307069218227369279489 93476874829032745118670715116924003917780902034568438413296425945140385172086924620195189791559349177135863617302013963058502494516074311545061658386404055780362435981743441124959494894636439931243965740323297738761474054717977750066338668579233130406233492759209054159409020110511913110174631197311145007973224549186128618045954313576739804861449995939146233748449398462902483820583153534609113684639744
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_13 : (13 ^ 28 : ℕ).divisors.card = 29 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 13)]
  have h_29 : (29 ^ 12 : ℕ).divisors.card = 13 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 29)]
  have hb : (13 ^ 28 * (29 ^ 12) : ℕ) = 5485166808622950274816096646984255651590233675361 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (5485166808622950274816096646984255651590233675361 : ℕ).divisors.card = 377 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (13 ^ 28 : ℕ).Coprime (29 ^ 12)), h_13, h_29]
  exact ⟨_, candidate_of_prime_power_window
    (n := 4901) (p := 13) (m := 377) (b := 5485166808622950274816096646984255651590233675361) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_289 : ∃ W, Candidate 289 W := by
  have hq : Nat.Prime 58823530636115969 := by
    refine prime_of_literal_certificate 219134728 27 3 58823530636115969 29411765318057984
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_17 : (17 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have hb : (17 ^ 16 : ℕ) = 48661191875666868481 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (48661191875666868481 : ℕ).divisors.card = 17 := by
    rw [← hb, h_17]
  exact ⟨_, candidate_of_prime_power_window
    (n := 289) (p := 17) (m := 17) (b := 48661191875666868481) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_4913 : ∃ W, Candidate 4913 W := by
  have hq : Nat.Prime 711081557824939243128825966049395164111511016705701273343971093466326835532725784445804075053502028629446362789794294302756948932058243299936660335612394318284092805741869292563615705607250306011927578033408367165188711526367086753289160469442652094336614382890477900477239578719158273 := by
    refine prime_of_literal_certificate 14578118310070021311005627427666883120903035426149294685087017839123713152487081555374336387719322116428968385088858143547426983411578078158008 473 5 711081557824939243128825966049395164111511016705701273343971093466326835532725784445804075053502028629446362789794294302756948932058243299936660335612394318284092805741869292563615705607250306011927578033408367165188711526367086753289160469442652094336614382890477900477239578719158273 355540778912469621564412983024697582055755508352850636671985546733163417766362892222902037526751014314723181394897147151378474466029121649968330167806197159142046402870934646281807852803625153005963789016704183582594355763183543376644580234721326047168307191445238950238619789359579136
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_17 : (17 ^ 288 : ℕ).divisors.card = 289 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have hb : (17 ^ 288 : ℕ) = 2340396052605384414573649296562337618238871410589651900007569253866895333003374765136209766975144674145429139762803112477384175005556366479985232103978710617821131033347763006059017827340124626600626791611179165117081876702101373248059476405797548436127091768164028529077307790524668332263583282117847409009109326313019792068860915393918429264915879395841 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (2340396052605384414573649296562337618238871410589651900007569253866895333003374765136209766975144674145429139762803112477384175005556366479985232103978710617821131033347763006059017827340124626600626791611179165117081876702101373248059476405797548436127091768164028529077307790524668332263583282117847409009109326313019792068860915393918429264915879395841 : ℕ).divisors.card = 289 := by
    rw [← hb, h_17]
  exact ⟨_, candidate_of_prime_power_window
    (n := 4913) (p := 17) (m := 289) (b := 2340396052605384414573649296562337618238871410589651900007569253866895333003374765136209766975144674145429139762803112477384175005556366479985232103978710617821131033347763006059017827340124626600626791611179165117081876702101373248059476405797548436127091768164028529077307790524668332263583282117847409009109326313019792068860915393918429264915879395841) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_5491 : ∃ W, Candidate 5491 W := by
  have hq : Nat.Prime 28972859642056700953023736642542465024181041059705822323028280759769231211500267346649447017618907729581437168791306386786682986567141234700505031503077644840642916188059737134057144930086628367601732514400936872334744466748061675495118638093383329777529529228805280883585790527623708500912180563275019575798598741468776838998205494854680577 := by
    refine prime_of_literal_certificate 119953746473388042749311714771718242986914329209433875785754576915054689233852065708646966769409051805354877358751599906792349362392184467062398930065091314930818500220359 565 5 28972859642056700953023736642542465024181041059705822323028280759769231211500267346649447017618907729581437168791306386786682986567141234700505031503077644840642916188059737134057144930086628367601732514400936872334744466748061675495118638093383329777529529228805280883585790527623708500912180563275019575798598741468776838998205494854680577 14486429821028350476511868321271232512090520529852911161514140379884615605750133673324723508809453864790718584395653193393341493283570617350252515751538822420321458094029868567028572465043314183800866257200468436167372233374030837747559319046691664888764764614402640441792895263811854250456090281637509787899299370734388419499102747427340288
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_17 : (17 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have h_19 : (19 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (17 ^ 18 * (19 ^ 16) : ℕ) = 4056375958475249785981246390006713806380129 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (4056375958475249785981246390006713806380129 : ℕ).divisors.card = 323 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (17 ^ 18 : ℕ).Coprime (19 ^ 16)), h_17, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 5491) (p := 17) (m := 323) (b := 4056375958475249785981246390006713806380129) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_6137 : ∃ W, Candidate 6137 W := by
  have hq : Nat.Prime 475496322428900496415515762152238724547320377082211266612884568844873855964510472181776727314381850915535911846714593328335416457370443960219652986149469108485816991012443280344492380504997053654926878580094052262323442814697241980424751986325002888555498731519851881874676583425754347454452971687723957321231762222497525687336744580440104477364690534795395278889656055080075395073 := by
    refine prime_of_literal_certificate 13340125246960359812273892686128914880921899901106472666883914429340105567865106334609957774952954740285624511104366192839909969427093295906159713769484227848683002117811299217753790842657566 632 3 475496322428900496415515762152238724547320377082211266612884568844873855964510472181776727314381850915535911846714593328335416457370443960219652986149469108485816991012443280344492380504997053654926878580094052262323442814697241980424751986325002888555498731519851881874676583425754347454452971687723957321231762222497525687336744580440104477364690534795395278889656055080075395073 237748161214450248207757881076119362273660188541105633306442284422436927982255236090888363657190925457767955923357296664167708228685221980109826493074734554242908495506221640172246190252498526827463439290047026131161721407348620990212375993162501444277749365759925940937338291712877173727226485843861978660615881111248762843668372290220052238682345267397697639444828027540037697536
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_17 : (17 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have h_19 : (19 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (17 ^ 18 * (19 ^ 18) : ℕ) = 1464351721009565172739229946792423684103226569 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (1464351721009565172739229946792423684103226569 : ℕ).divisors.card = 361 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (17 ^ 18 : ℕ).Coprime (19 ^ 18)), h_17, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 6137) (p := 17) (m := 361) (b := 1464351721009565172739229946792423684103226569) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_6647 : ∃ W, Candidate 6647 W := by
  have hq : Nat.Prime 20960657282152909312303118785150425151321389097388683388707191688102139756565367494954590781311108468907748637389829560092991680178945431894264548213882842337458681579181838418902096740859975354633923268762376461638759188059722523587995444136202126606212105639034191760741804592451444395574714381964983454105452029200571453923434206280243918767150995195955378468675642806711611209960373660638920700784260811849729 := by
    refine prime_of_literal_certificate 130574348396475587363282908295016127546197488195868983449633050429890713919412960201174962243378868849582084122528413363895340553253340210607809668663970383848021562658510241350238663535873307983981891452229 684 3 20960657282152909312303118785150425151321389097388683388707191688102139756565367494954590781311108468907748637389829560092991680178945431894264548213882842337458681579181838418902096740859975354633923268762376461638759188059722523587995444136202126606212105639034191760741804592451444395574714381964983454105452029200571453923434206280243918767150995195955378468675642806711611209960373660638920700784260811849729 10480328641076454656151559392575212575660694548694341694353595844051069878282683747477295390655554234453874318694914780046495840089472715947132274106941421168729340789590919209451048370429987677316961634381188230819379594029861261793997722068101063303106052819517095880370902296225722197787357190982491727052726014600285726961717103140121959383575497597977689234337821403355805604980186830319460350392130405924864
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_17 : (17 ^ 22 : ℕ).divisors.card = 23 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 17)]
  have h_23 : (23 ^ 16 : ℕ).divisors.card = 17 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 23)]
  have hb : (17 ^ 22 * (23 ^ 16) : ℕ) = 7203136530425829739296185029729749762350318716129 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (7203136530425829739296185029729749762350318716129 : ℕ).divisors.card = 391 := by
    rw [← hb, Nat.Coprime.card_divisors_mul (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : (17 ^ 22 : ℕ).Coprime (23 ^ 16)), h_17, h_23]
  exact ⟨_, candidate_of_prime_power_window
    (n := 6647) (p := 17) (m := 391) (b := 7203136530425829739296185029729749762350318716129) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_361 : ∃ W, Candidate 361 W := by
  have hq : Nat.Prime 5263157914993950721 := by
    refine prime_of_literal_certificate 1225424445 31 11 5263157914993950721 2631578957496975360
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_19 : (19 ^ 18 : ℕ).divisors.card = 19 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (19 ^ 18 : ℕ) = 104127350297911241532841 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (104127350297911241532841 : ℕ).divisors.card = 19 := by
    rw [← hb, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 361) (p := 19) (m := 19) (b := 104127350297911241532841) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_6859 : ∃ W, Candidate 6859 W := by
  have hq : Nat.Prime 26602838683283403369133272802754552497926359952464708297984092679640225915746851149152018804664501902779668715395120020817893285099611250983207065538738295595193892954397656154798616549780504208576169177689544976546160003946615131721452337572886973553898720752476539687229325478652246621564632310787861119420303249592475188919412252900556773753039316058113 := by
    refine prime_of_literal_certificate 3282468321841772891720259136220363836680328388339652861156833517286947938284768382466355146771828857242453360652359630760610006858353538341869725371569988609130877491571155609344 590 3 26602838683283403369133272802754552497926359952464708297984092679640225915746851149152018804664501902779668715395120020817893285099611250983207065538738295595193892954397656154798616549780504208576169177689544976546160003946615131721452337572886973553898720752476539687229325478652246621564632310787861119420303249592475188919412252900556773753039316058113 13301419341641701684566636401377276248963179976232354148992046339820112957873425574576009402332250951389834357697560010408946642549805625491603532769369147797596946477198828077399308274890252104288084588844772488273080001973307565860726168786443486776949360376238269843614662739326123310782316155393930559710151624796237594459706126450278386876519658029056
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_19 : (19 ^ 360 : ℕ).divisors.card = 361 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 19)]
  have hb : (19 ^ 360 : ℕ) = 22454135703741480247312986583970147937178662298077589339862360058916263994467977070974204671377126253024895637296442781480661136422269765805274423536607216617594180996820205758206078300865047460451496712796954113009485537166850880483726862994644204478371635563276820584961209361290320660649113607274405859807802611091046588995611364822335164659068180239605179530481715862135930506758487902708953961817591092298648045084519254576828540048751096402476465994480801 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (22454135703741480247312986583970147937178662298077589339862360058916263994467977070974204671377126253024895637296442781480661136422269765805274423536607216617594180996820205758206078300865047460451496712796954113009485537166850880483726862994644204478371635563276820584961209361290320660649113607274405859807802611091046588995611364822335164659068180239605179530481715862135930506758487902708953961817591092298648045084519254576828540048751096402476465994480801 : ℕ).divisors.card = 361 := by
    rw [← hb, h_19]
  exact ⟨_, candidate_of_prime_power_window
    (n := 6859) (p := 19) (m := 361) (b := 22454135703741480247312986583970147937178662298077589339862360058916263994467977070974204671377126253024895637296442781480661136422269765805274423536607216617594180996820205758206078300865047460451496712796954113009485537166850880483726862994644204478371635563276820584961209361290320660649113607274405859807802611091046588995611364822335164659068180239605179530481715862135930506758487902708953961817591092298648045084519254576828540048751096402476465994480801) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_529 : ∃ W, Candidate 529 W := by
  have hq : Nat.Prime 43478260873500597157889 := by
    refine prime_of_literal_certificate 158172991627 37 3 43478260873500597157889 21739130436750298578944
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_23 : (23 ^ 22 : ℕ).divisors.card = 23 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 23)]
  have hb : (23 ^ 22 : ℕ) = 907846434775996175406740561329 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (907846434775996175406740561329 : ℕ).divisors.card = 23 := by
    rw [← hb, h_23]
  exact ⟨_, candidate_of_prime_power_window
    (n := 529) (p := 23) (m := 23) (b := 907846434775996175406740561329) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_841 : ∃ W, Candidate 841 W := by
  have hq : Nat.Prime 34482758620690490576986963969 := by
    refine prime_of_literal_certificate 122507368234503 47 13 34482758620690490576986963969 17241379310345245288493481984
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_29 : (29 ^ 28 : ℕ).divisors.card = 29 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 29)]
  have hb : (29 ^ 28 : ℕ) = 88540901833145211536614766025207452637361 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (88540901833145211536614766025207452637361 : ℕ).divisors.card = 29 := by
    rw [← hb, h_29]
  exact ⟨_, candidate_of_prime_power_window
    (n := 841) (p := 29) (m := 29) (b := 88540901833145211536614766025207452637361) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_961 : ∃ W, Candidate 961 W := by
  have hq : Nat.Prime 3225806451613075625274853294081 := by
    refine prime_of_literal_certificate 1432545838226085 50 7 3225806451613075625274853294081 1612903225806537812637426647040
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_31 : (31 ^ 30 : ℕ).divisors.card = 31 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 31)]
  have hb : (31 ^ 30 : ℕ) = 550618520345910837374536871905139185678862401 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (550618520345910837374536871905139185678862401 : ℕ).divisors.card = 31 := by
    rw [← hb, h_31]
  exact ⟨_, candidate_of_prime_power_window
    (n := 961) (p := 31) (m := 31) (b := 550618520345910837374536871905139185678862401) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1369 : ∃ W, Candidate 1369 W := by
  have hq : Nat.Prime 2702702702702702936509069486983217153 := by
    refine prime_of_literal_certificate 1172110456741085976 60 5 2702702702702702936509069486983217153 1351351351351351468254534743491608576
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_37 : (37 ^ 36 : ℕ).divisors.card = 37 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 37)]
  have hb : (37 ^ 36 : ℕ) = 285273917723723876056171083405292782327767461712708093041 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (285273917723723876056171083405292782327767461712708093041 : ℕ).divisors.card = 37 := by
    rw [← hb, h_37]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1369) (p := 37) (m := 37) (b := 285273917723723876056171083405292782327767461712708093041) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1681 : ∃ W, Candidate 1681 W := by
  have hq : Nat.Prime 24390243902439024440510542150549735735297 := by
    refine prime_of_literal_certificate 82637360707736618616 67 5 24390243902439024440510542150549735735297 12195121951219512220255271075274867867648
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_41 : (41 ^ 40 : ℕ).divisors.card = 41 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 41)]
  have hb : (41 ^ 40 : ℕ) = 32460430015431999968619493682032835511850959272235390105491169601 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (32460430015431999968619493682032835511850959272235390105491169601 : ℕ).divisors.card = 41 := by
    rw [← hb, h_41]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1681) (p := 41) (m := 41) (b := 32460430015431999968619493682032835511850959272235390105491169601) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_1849 : ∃ W, Candidate 1849 W := by
  have hq : Nat.Prime 2325581395348837209310829957541378083782657 := by
    refine prime_of_literal_certificate 984922031691046905897 70 5 2325581395348837209310829957541378083782657 1162790697674418604655414978770689041891328
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_43 : (43 ^ 42 : ℕ).divisors.card = 43 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 43)]
  have hb : (43 ^ 42 : ℕ) = 403343566675122500462878634623535631588559593930513766350645748813849 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (403343566675122500462878634623535631588559593930513766350645748813849 : ℕ).divisors.card = 43 := by
    rw [← hb, h_43]
  exact ⟨_, candidate_of_prime_power_window
    (n := 1849) (p := 43) (m := 43) (b := 403343566675122500462878634623535631588559593930513766350645748813849) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2209 : ∃ W, Candidate 2209 W := by
  have hq : Nat.Prime 21276595744680851063829836952532540744437596161 := by
    refine prime_of_literal_certificate 140796700009025987212155 76 11 21276595744680851063829836952532540744437596161 10638297872340425531914918476266270372218798080
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_47 : (47 ^ 46 : ℕ).divisors.card = 47 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 47)]
  have hb : (47 ^ 46 : ℕ) = 82509026882222311120566982684134696912730742581791615268985651657159497554529 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (82509026882222311120566982684134696912730742581791615268985651657159497554529 : ℕ).divisors.card = 47 := by
    rw [← hb, h_47]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2209) (p := 47) (m := 47) (b := 82509026882222311120566982684134696912730742581791615268985651657159497554529) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_2809 : ∃ W, Candidate 2809 W := by
  have hq : Nat.Prime 18867924528301886792452832235961753225940062288478209 := by
    refine prime_of_literal_certificate 121931104444726956791186436 86 7 18867924528301886792452832235961753225940062288478209 9433962264150943396226416117980876612970031144239104
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_53 : (53 ^ 52 : ℕ).divisors.card = 53 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 53)]
  have hb : (53 ^ 52 : ℕ) = 459563172924956832688256726794428783368555719409163034801983601501447558663211760401059441 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (459563172924956832688256726794428783368555719409163034801983601501447558663211760401059441 : ℕ).divisors.card = 53 := by
    rw [← hb, h_53]
  exact ⟨_, candidate_of_prime_power_window
    (n := 2809) (p := 53) (m := 53) (b := 459563172924956832688256726794428783368555719409163034801983601501447558663211760401059441) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_3481 : ∃ W, Candidate 3481 W := by
  have hq : Nat.Prime 16949152542372881355932203432231568355651262945547413094401 := by
    refine prime_of_literal_certificate 106964190538442278699895398950 96 11 16949152542372881355932203432231568355651262945547413094401 8474576271186440677966101716115784177825631472773706547200
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_59 : (59 ^ 58 : ℕ).divisors.card = 59 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 59)]
  have hb : (59 ^ 58 : ℕ) = 5121729941278512807029401717515246177106490009021741095849803062098908784137906101639906158615246651321 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (5121729941278512807029401717515246177106490009021741095849803062098908784137906101639906158615246651321 : ℕ).divisors.card = 59 := by
    rw [← hb, h_59]
  exact ⟨_, candidate_of_prime_power_window
    (n := 3481) (p := 59) (m := 59) (b := 5121729941278512807029401717515246177106490009021741095849803062098908784137906101639906158615246651321) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_3721 : ∃ W, Candidate 3721 W := by
  have hq : Nat.Prime 1639344262295081967213114754155495892552945812060258747547649 := by
    refine prime_of_literal_certificate 646607299361485086403056201074 100 3 1639344262295081967213114754155495892552945812060258747547649 819672131147540983606557377077747946276472906030129373773824
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_61 : (61 ^ 60 : ℕ).divisors.card = 61 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 61)]
  have hb : (61 ^ 60 : ℕ) = 131761976435179406132196092433364887532027760376902021502793108974253317853960174265517563410623294238695601 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (131761976435179406132196092433364887532027760376902021502793108974253317853960174265517563410623294238695601 : ℕ).divisors.card = 61 := by
    rw [← hb, h_61]
  exact ⟨_, candidate_of_prime_power_window
    (n := 3721) (p := 61) (m := 61) (b := 131761976435179406132196092433364887532027760376902021502793108974253317853960174265517563410623294238695601) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_4489 : ∃ W, Candidate 4489 W := by
  have hq : Nat.Prime 1492537313432835820895522388059733968774696585286605338162933792769 := by
    refine prime_of_literal_certificate 1149808922022230360033419667214907 109 3 1492537313432835820895522388059733968774696585286605338162933792769 746268656716417910447761194029866984387348292643302669081466896384
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_67 : (67 ^ 66 : ℕ).divisors.card = 67 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 67)]
  have hb : (67 ^ 66 : ℕ) = 3318462988691948907650286963263936624986304603548631220018837549610370323146990243798546901044939902470099862517164959369 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (3318462988691948907650286963263936624986304603548631220018837549610370323146990243798546901044939902470099862517164959369 : ℕ).divisors.card = 67 := by
    rw [← hb, h_67]
  exact ⟨_, candidate_of_prime_power_window
    (n := 4489) (p := 67) (m := 67) (b := 3318462988691948907650286963263936624986304603548631220018837549610370323146990243798546901044939902470099862517164959369) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_5041 : ∃ W, Candidate 5041 W := by
  have hq : Nat.Prime 14084507042253521126760563380281692084533120939991719673836296032223233 := by
    refine prime_of_literal_certificate 84768043326902986490139874233491531 116 3 14084507042253521126760563380281692084533120939991719673836296032223233 7042253521126760563380281690140846042266560469995859836918148016111616
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_71 : (71 ^ 70 : ℕ).divisors.card = 71 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 71)]
  have hb : (71 ^ 70 : ℕ) = 3873329203992417009259634882073981105565962676306417757940196926401533887296928442325923504906385876532346735107685898869931408401 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (3873329203992417009259634882073981105565962676306417757940196926401533887296928442325923504906385876532346735107685898869931408401 : ℕ).divisors.card = 71 := by
    rw [← hb, h_71]
  exact ⟨_, candidate_of_prime_power_window
    (n := 5041) (p := 71) (m := 71) (b := 3873329203992417009259634882073981105565962676306417757940196926401533887296928442325923504906385876532346735107685898869931408401) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_5329 : ∃ W, Candidate 5329 W := by
  have hq : Nat.Prime 1369863013698630136986301369863013714828608338159277892395194275583754241 := by
    refine prime_of_literal_certificate 1030570389762005486438344361400324990 119 7 1369863013698630136986301369863013714828608338159277892395194275583754241 684931506849315068493150684931506857414304169079638946197597137791877120
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_73 : (73 ^ 72 : ℕ).divisors.card = 73 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 73)]
  have hb : (73 ^ 72 : ℕ) = 144293221189140913977721362472630969667936700167295864603630115326503858757762265588581306363043032189947455021651994654634591644685121 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (144293221189140913977721362472630969667936700167295864603630115326503858757762265588581306363043032189947455021651994654634591644685121 : ℕ).divisors.card = 73 := by
    rw [← hb, h_73]
  exact ⟨_, candidate_of_prime_power_window
    (n := 5329) (p := 73) (m := 73) (b := 144293221189140913977721362472630969667936700167295864603630115326503858757762265588581306363043032189947455021651994654634591644685121) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_6241 : ∃ W, Candidate 6241 W := by
  have hq : Nat.Prime 1265822784810126582278481012658227848207940514729636549604960686909049534414849 := by
    refine prime_of_literal_certificate 929979707929024927190456121220131074302 129 3 1265822784810126582278481012658227848207940514729636549604960686909049534414849 632911392405063291139240506329113924103970257364818274802480343454524767207424
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_79 : (79 ^ 78 : ℕ).divisors.card = 79 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 79)]
  have hb : (79 ^ 78 : ℕ) = 10349351102165202017838939611629072128716353171366929978189013592011416608818649908774907058320461062890047170791983211117391437545402355969004300961 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (10349351102165202017838939611629072128716353171366929978189013592011416608818649908774907058320461062890047170791983211117391437545402355969004300961 : ℕ).divisors.card = 79 := by
    rw [← hb, h_79]
  exact ⟨_, candidate_of_prime_power_window
    (n := 6241) (p := 79) (m := 79) (b := 10349351102165202017838939611629072128716353171366929978189013592011416608818649908774907058320461062890047170791983211117391437545402355969004300961) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_6889 : ∃ W, Candidate 6889 W := by
  have hq : Nat.Prime 12048192771084337349397590361445783132544279032932396395995599224437848602293829633 := by
    refine prime_of_literal_certificate 69153235058728321957874655098258993659406 136 3 12048192771084337349397590361445783132544279032932396395995599224437848602293829633 6024096385542168674698795180722891566272139516466198197997799612218924301146914816
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_83 : (83 ^ 82 : ℕ).divisors.card = 83 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 83)]
  have hb : (83 ^ 82 : ℕ) = 23142143105843883106347907739738915438152122155459116954694441241711724821229283088607729568518977236757089752447093463199880535078982378781019924611412200489 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (23142143105843883106347907739738915438152122155459116954694441241711724821229283088607729568518977236757089752447093463199880535078982378781019924611412200489 : ℕ).divisors.card = 83 := by
    rw [← hb, h_83]
  exact ⟨_, candidate_of_prime_power_window
    (n := 6889) (p := 83) (m := 83) (b := 23142143105843883106347907739738915438152122155459116954694441241711724821229283088607729568518977236757089752447093463199880535078982378781019924611412200489) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_7921 : ∃ W, Candidate 7921 W := by
  have hq : Nat.Prime 11235955056179775280898876404494382022471932225666107526439114644398772222307795099189249 := by
    refine prime_of_literal_certificate 62979706261789531277470992507411960956416391 146 3 11235955056179775280898876404494382022471932225666107526439114644398772222307795099189249 5617977528089887640449438202247191011235966112833053763219557322199386111153897549594624
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_89 : (89 ^ 88 : ℕ).divisors.card = 89 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 89)]
  have hb : (89 ^ 88 : ℕ) = 3518200489958025864337678024309846756733315123540625296695839298897910812464401317101546874929195737292738257938201464303754762366997367842546881847289905457525799287554881 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (3518200489958025864337678024309846756733315123540625296695839298897910812464401317101546874929195737292738257938201464303754762366997367842546881847289905457525799287554881 : ℕ).divisors.card = 89 := by
    rw [← hb, h_89]
  exact ⟨_, candidate_of_prime_power_window
    (n := 7921) (p := 89) (m := 89) (b := 3518200489958025864337678024309846756733315123540625296695839298897910812464401317101546874929195737292738257938201464303754762366997367842546881847289905457525799287554881) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_9409 : ∃ W, Candidate 9409 W := by
  have hq : Nat.Prime 1030927835051546391752577319587628865979381443381472396500959107420486286960434192625512554168321 := by
    refine prime_of_literal_certificate 705389449261445448878327150093586970079062269445 159 3 1030927835051546391752577319587628865979381443381472396500959107420486286960434192625512554168321 515463917525773195876288659793814432989690721690736198250479553710243143480217096312756277084160
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_97 : (97 ^ 96 : ℕ).divisors.card = 97 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 97)]
  have hb : (97 ^ 96 : ℕ) = 53713875667199602763383619055819546624065871917875393452989999103263589851344312332588371332285807008773270534412491338997594694198130247342481322561769642258629032948301084725234139984389121 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (53713875667199602763383619055819546624065871917875393452989999103263589851344312332588371332285807008773270534412491338997594694198130247342481322561769642258629032948301084725234139984389121 : ℕ).divisors.card = 97 := by
    rw [← hb, h_97]
  exact ⟨_, candidate_of_prime_power_window
    (n := 9409) (p := 97) (m := 97) (b := 53713875667199602763383619055819546624065871917875393452989999103263589851344312332588371332285807008773270534412491338997594694198130247342481322561769642258629032948301084725234139984389121) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_10201 : ∃ W, Candidate 10201 W := by
  have hq : Nat.Prime 9900990099009900990099009900990099009900990099045771816005444497535100938876247838070281042124603393 := by
    refine prime_of_literal_certificate 52926033863211794973079930042603601560696967923064 166 3 9900990099009900990099009900990099009900990099045771816005444497535100938876247838070281042124603393 4950495049504950495049504950495049504950495049522885908002722248767550469438123919035140521062301696
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_101 : (101 ^ 100 : ℕ).divisors.card = 101 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 101)]
  have hb : (101 ^ 100 : ℕ) = 270481382942152609326719471080753083367793838278100277689020104911710151430673927943945601434674459097335651375483564268312519281766832427980496322329650055217977882315938008175933291885667484249510001 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (270481382942152609326719471080753083367793838278100277689020104911710151430673927943945601434674459097335651375483564268312519281766832427980496322329650055217977882315938008175933291885667484249510001 : ℕ).divisors.card = 101 := by
    rw [← hb, h_101]
  exact ⟨_, candidate_of_prime_power_window
    (n := 10201) (p := 101) (m := 101) (b := 270481382942152609326719471080753083367793838278100277689020104911710151430673927943945601434674459097335651375483564268312519281766832427980496322329650055217977882315938008175933291885667484249510001) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_10609 : ∃ W, Candidate 10609 W := by
  have hq : Nat.Prime 970873786407766990291262135922330097087378640776846050460911845116872651892709072749062665430932389889 := by
    refine prime_of_literal_certificate 648729298566066904403042831832883951168737106821712 169 3 970873786407766990291262135922330097087378640776846050460911845116872651892709072749062665430932389889 485436893203883495145631067961165048543689320388423025230455922558436325946354536374531332715466194944
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_103 : (103 ^ 102 : ℕ).divisors.card = 103 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 103)]
  have hb : (103 ^ 102 : ℕ) = 20389046668490393191513822455840419870929354898268323602364541616849226136011049032827348729143133003064598385505414381084952122537255442597575673020545094849493719412647085231020424675418561469108812438609 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (20389046668490393191513822455840419870929354898268323602364541616849226136011049032827348729143133003064598385505414381084952122537255442597575673020545094849493719412647085231020424675418561469108812438609 : ℕ).divisors.card = 103 := by
    rw [← hb, h_103]
  exact ⟨_, candidate_of_prime_power_window
    (n := 10609) (p := 103) (m := 103) (b := 20389046668490393191513822455840419870929354898268323602364541616849226136011049032827348729143133003064598385505414381084952122537255442597575673020545094849493719412647085231020424675418561469108812438609) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_11449 : ∃ W, Candidate 11449 W := by
  have hq : Nat.Prime 9345794392523364485981308411214953271028037383177594894093037667509564154383368256392565673881994040180737 := by
    refine prime_of_literal_certificate 48787323125222613283815283059862037799634872957525113 176 3 9345794392523364485981308411214953271028037383177594894093037667509564154383368256392565673881994040180737 4672897196261682242990654205607476635514018691588797447046518833754782077191684128196282836940997020090368
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_107 : (107 ^ 106 : ℕ).divisors.card = 107 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 107)]
  have hb : (107 ^ 106 : ℕ) = 130220822657240283427876737191327843083875549474984965413461930131457766149367351290730656115616724720968109045105224311585353572638015521148390128903450107415726736171610024912809825201728605450447909822981536861849 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (130220822657240283427876737191327843083875549474984965413461930131457766149367351290730656115616724720968109045105224311585353572638015521148390128903450107415726736171610024912809825201728605450447909822981536861849 : ℕ).divisors.card = 107 := by
    rw [← hb, h_107]
  exact ⟨_, candidate_of_prime_power_window
    (n := 11449) (p := 107) (m := 107) (b := 130220822657240283427876737191327843083875549474984965413461930131457766149367351290730656115616724720968109045105224311585353572638015521148390128903450107415726736171610024912809825201728605450447909822981536861849) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_11881 : ∃ W, Candidate 11881 W := by
  have hq : Nat.Prime 917431192660550458715596330275229357798165137614678992036347845319833120704056779817719126467565552607952897 := by
    refine prime_of_literal_certificate 598651786054910507037641661399683261990932500740272221 179 5 917431192660550458715596330275229357798165137614678992036347845319833120704056779817719126467565552607952897 458715596330275229357798165137614678899082568807339496018173922659916560352028389908859563233782776303976448
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_109 : (109 ^ 108 : ℕ).divisors.card = 109 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 109)]
  have hb : (109 ^ 108 : ℕ) = 11016960126173405456464265050799457898102547647276193484609673121976369131362680094210115611786531638324114953830991768088727075660998119935943818707856953605178401222683929367490991194892247896750207944275403332327615921 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (11016960126173405456464265050799457898102547647276193484609673121976369131362680094210115611786531638324114953830991768088727075660998119935943818707856953605178401222683929367490991194892247896750207944275403332327615921 : ℕ).divisors.card = 109 := by
    rw [← hb, h_109]
  exact ⟨_, candidate_of_prime_power_window
    (n := 11881) (p := 109) (m := 109) (b := 11016960126173405456464265050799457898102547647276193484609673121976369131362680094210115611786531638324114953830991768088727075660998119935943818707856953605178401222683929367490991194892247896750207944275403332327615921) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_12769 : ∃ W, Candidate 12769 W := by
  have hq : Nat.Prime 8849557522123893805309734513274336283185840707964601789400838187049398809971764725794796076807395554487022125057 := by
    refine prime_of_literal_certificate 90228214435820305955618004829321730582151054453387258879 185 5 8849557522123893805309734513274336283185840707964601789400838187049398809971764725794796076807395554487022125057 4424778761061946902654867256637168141592920353982300894700419093524699404985882362897398038403697777243511062528
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_113 : (113 ^ 112 : ℕ).divisors.card = 113 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 113)]
  have hb : (113 ^ 112 : ℕ) = 88061417144438172159571946604264488876686427258681949196015663681987697122240002124251376969464869656199830132778503023642329224569671098119233750796856280227903558005501552963199911554008191420377595111657175998084538355710490881 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (88061417144438172159571946604264488876686427258681949196015663681987697122240002124251376969464869656199830132778503023642329224569671098119233750796856280227903558005501552963199911554008191420377595111657175998084538355710490881 : ℕ).divisors.card = 113 := by
    rw [← hb, h_113]
  exact ⟨_, candidate_of_prime_power_window
    (n := 12769) (p := 113) (m := 113) (b := 88061417144438172159571946604264488876686427258681949196015663681987697122240002124251376969464869656199830132778503023642329224569671098119233750796856280227903558005501552963199911554008191420377595111657175998084538355710490881) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_16129 : ∃ W, Candidate 16129 W := by
  have hq : Nat.Prime 787401574803149606299212598425196850393700787401574803149607189595041151509883141852845598196124302111503068369278254220050433 := by
    refine prime_of_literal_certificate 478516799786320566801801185237767919582788829410768880190477643 209 3 787401574803149606299212598425196850393700787401574803149607189595041151509883141852845598196124302111503068369278254220050433 393700787401574803149606299212598425196850393700787401574803594797520575754941570926422799098062151055751534184639127110025216
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_127 : (127 ^ 126 : ℕ).divisors.card = 127 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 127)]
  have hb : (127 ^ 126 : ℕ) = 12002420566895453349456181076145107956990687712986274801003019498908102178043566459223862967010326809480609311438019155077701985255088687968272607627631865517528989619513280645276667776741790111636614433530162127926120831138961714861402607867749665021752516321247489 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (12002420566895453349456181076145107956990687712986274801003019498908102178043566459223862967010326809480609311438019155077701985255088687968272607627631865517528989619513280645276667776741790111636614433530162127926120831138961714861402607867749665021752516321247489 : ℕ).divisors.card = 127 := by
    rw [← hb, h_127]
  exact ⟨_, candidate_of_prime_power_window
    (n := 16129) (p := 127) (m := 127) (b := 12002420566895453349456181076145107956990687712986274801003019498908102178043566459223862967010326809480609311438019155077701985255088687968272607627631865517528989619513280645276667776741790111636614433530162127926120831138961714861402607867749665021752516321247489) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_17161 : ∃ W, Candidate 17161 W := by
  have hq : Nat.Prime 7633587786259541984732824427480916030534351145038167938931297714297735207485134959896864356843945991876774719944009344217115525121 := by
    refine prime_of_literal_certificate 72485249967632051507429330301999672932984472012365992109005954170 215 11 7633587786259541984732824427480916030534351145038167938931297714297735207485134959896864356843945991876774719944009344217115525121 3816793893129770992366412213740458015267175572519083969465648857148867603742567479948432178421972995938387359972004672108557762560
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_131 : (131 ^ 130 : ℕ).divisors.card = 131 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 131)]
  have hb : (131 ^ 130 : ℕ) = 175901051363020947258603069704860840718477356754388273578705997130023716439966849861284576499181171804140086480795914165574552264321083855887843374078435516651715225528704750127885955295030947898286220262883222944744328706140050399628071163504559397263253964234155016094043401 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (175901051363020947258603069704860840718477356754388273578705997130023716439966849861284576499181171804140086480795914165574552264321083855887843374078435516651715225528704750127885955295030947898286220262883222944744328706140050399628071163504559397263253964234155016094043401 : ℕ).divisors.card = 131 := by
    rw [← hb, h_131]
  exact ⟨_, candidate_of_prime_power_window
    (n := 17161) (p := 131) (m := 131) (b := 175901051363020947258603069704860840718477356754388273578705997130023716439966849861284576499181171804140086480795914165574552264321083855887843374078435516651715225528704750127885955295030947898286220262883222944744328706140050399628071163504559397263253964234155016094043401) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_18769 : ∃ W, Candidate 18769 W := by
  have hq : Nat.Prime 7299270072992700729927007299270072992700729927007299270072992700736645858753987104017810501412782677460679965252786337132370077530718209 := by
    refine prime_of_literal_certificate 67686243625682872002403928130431377981159941218207865008267136111697 225 3 7299270072992700729927007299270072992700729927007299270072992700736645858753987104017810501412782677460679965252786337132370077530718209 3649635036496350364963503649635036496350364963503649635036496350368322929376993552008905250706391338730339982626393168566185038765359104
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_137 : (137 ^ 136 : ℕ).divisors.card = 137 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 137)]
  have hb : (137 ^ 136 : ℕ) = 392642343603412994492702723841497000124175621757338469774578993605190253206228467270413389662108582387756453645167393864933101009539867377387021579878475154476477464745127382674077659869932450509265811613787981920042134739311903449835809329748068849733707319609879706472777582869996188331841 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (392642343603412994492702723841497000124175621757338469774578993605190253206228467270413389662108582387756453645167393864933101009539867377387021579878475154476477464745127382674077659869932450509265811613787981920042134739311903449835809329748068849733707319609879706472777582869996188331841 : ℕ).divisors.card = 137 := by
    rw [← hb, h_137]
  exact ⟨_, candidate_of_prime_power_window
    (n := 18769) (p := 137) (m := 137) (b := 392642343603412994492702723841497000124175621757338469774578993605190253206228467270413389662108582387756453645167393864933101009539867377387021579878475154476477464745127382674077659869932450509265811613787981920042134739311903449835809329748068849733707319609879706472777582869996188331841) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_19321 : ∃ W, Candidate 19321 W := by
  have hq : Nat.Prime 719424460431654676258992805755395683453237410071942446043165467626061447545541311018352411206750878778372454558983853355148114952307343361 := by
    refine prime_of_literal_certificate 833904260496272793554796596570962120811053232634395459184586119361155 228 19 719424460431654676258992805755395683453237410071942446043165467626061447545541311018352411206750878778372454558983853355148114952307343361 359712230215827338129496402877697841726618705035971223021582733813030723772770655509176205603375439389186227279491926677574057476153671680
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_139 : (139 ^ 138 : ℕ).divisors.card = 139 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 139)]
  have hb : (139 ^ 138 : ℕ) = 54455585898567083048346180775565239430396617642714117349042771014799815515903038340415395209336036576555002867518716624273278088592863264218816035142049088658606101166981048830940997516519176305275614224603552125844499514748583354527213698700935916260915243645739544152362067113354375215164075481 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (54455585898567083048346180775565239430396617642714117349042771014799815515903038340415395209336036576555002867518716624273278088592863264218816035142049088658606101166981048830940997516519176305275614224603552125844499514748583354527213698700935916260915243645739544152362067113354375215164075481 : ℕ).divisors.card = 139 := by
    rw [← hb, h_139]
  exact ⟨_, candidate_of_prime_power_window
    (n := 19321) (p := 139) (m := 139) (b := 54455585898567083048346180775565239430396617642714117349042771014799815515903038340415395209336036576555002867518716624273278088592863264218816035142049088658606101166981048830940997516519176305275614224603552125844499514748583354527213698700935916260915243645739544152362067113354375215164075481) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_22201 : ∃ W, Candidate 22201 W := by
  have hq : Nat.Prime 6711409395973154362416107382550335570469798657718120805369127516778523524492072748464498159837106569761609326973998322518546861876894787244797198337 := by
    refine prime_of_literal_certificate 59351923492729606016078015486628249401495197135454712337344109754715691624 245 3 6711409395973154362416107382550335570469798657718120805369127516778523524492072748464498159837106569761609326973998322518546861876894787244797198337 3355704697986577181208053691275167785234899328859060402684563758389261762246036374232249079918553284880804663486999161259273430938447393622398599168
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_149 : (149 ^ 148 : ℕ).divisors.card = 149 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 149)]
  have hb : (149 ^ 148 : ℕ) = 4281221768720953806720576409154822201682437779958170040589365790951219458966070044800644560546825033334841329667112425572162485209366916070999549161436659626509832828644578275957098360732949649871508025217541903927760575720070713994632215955378940498218377472826045408689293106307231873927352472269143501804908572314482801 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (4281221768720953806720576409154822201682437779958170040589365790951219458966070044800644560546825033334841329667112425572162485209366916070999549161436659626509832828644578275957098360732949649871508025217541903927760575720070713994632215955378940498218377472826045408689293106307231873927352472269143501804908572314482801 : ℕ).divisors.card = 149 := by
    rw [← hb, h_149]
  exact ⟨_, candidate_of_prime_power_window
    (n := 22201) (p := 149) (m := 149) (b := 4281221768720953806720576409154822201682437779958170040589365790951219458966070044800644560546825033334841329667112425572162485209366916070999549161436659626509832828644578275957098360732949649871508025217541903927760575720070713994632215955378940498218377472826045408689293106307231873927352472269143501804908572314482801) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_22801 : ∃ W, Candidate 22801 W := by
  have hq : Nat.Prime 662251655629139072847682119205298013245033112582781456953642384105960265069731005198852916302226136183215188316729506239436435721495280937100273254401 := by
    refine prime_of_literal_certificate 732072566259661531158578171151292149074733805727049018068234466345417053700 248 13 662251655629139072847682119205298013245033112582781456953642384105960265069731005198852916302226136183215188316729506239436435721495280937100273254401 331125827814569536423841059602649006622516556291390728476821192052980132534865502599426458151113068091607594158364753119718217860747640468550136627200
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_151 : (151 ^ 150 : ℕ).divisors.card = 151 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 151)]
  have hb : (151 ^ 150 : ℕ) = 702331413881268210171069979832571554738139339489278875661592574908755586748569248002868555477675702341188319937749017295581732085739229875125489841039225326333211926807085617416803952024057432519965038365784691227892509259881850441800025758616947586842583431618310342714711495139697377777399382568439517645482515722231357710001 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (702331413881268210171069979832571554738139339489278875661592574908755586748569248002868555477675702341188319937749017295581732085739229875125489841039225326333211926807085617416803952024057432519965038365784691227892509259881850441800025758616947586842583431618310342714711495139697377777399382568439517645482515722231357710001 : ℕ).divisors.card = 151 := by
    rw [← hb, h_151]
  exact ⟨_, candidate_of_prime_power_window
    (n := 22801) (p := 151) (m := 151) (b := 702331413881268210171069979832571554738139339489278875661592574908755586748569248002868555477675702341188319937749017295581732085739229875125489841039225326333211926807085617416803952024057432519965038365784691227892509259881850441800025758616947586842583431618310342714711495139697377777399382568439517645482515722231357710001) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_24649 : ∃ W, Candidate 24649 W := by
  have hq : Nat.Prime 636942675159235668789808917197452229299363057324840764331210191082802547770840730769674946680490565250758459552849588488669082380489263450459190074632306689 := by
    refine prime_of_literal_certificate 687593037825990814123117186528694233369108309270404568871313970554824188150026 258 17 636942675159235668789808917197452229299363057324840764331210191082802547770840730769674946680490565250758459552849588488669082380489263450459190074632306689 318471337579617834394904458598726114649681528662420382165605095541401273885420365384837473340245282625379229776424794244334541190244631725229595037316153344
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_157 : (157 ^ 156 : ℕ).divisors.card = 157 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 157)]
  have hb : (157 ^ 156 : ℕ) = 3633672447450930229697664146357452185622431888741743886588559276113761779129260520114841338060671528773712545383563332529004137495101339361384714852842558498146922295145983530599632196771359410623569187188231825575303077187429270233874102998795424670092668332711983867769411288814791024095464536291310488915155800617005901202894635172103194801 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (3633672447450930229697664146357452185622431888741743886588559276113761779129260520114841338060671528773712545383563332529004137495101339361384714852842558498146922295145983530599632196771359410623569187188231825575303077187429270233874102998795424670092668332711983867769411288814791024095464536291310488915155800617005901202894635172103194801 : ℕ).divisors.card = 157 := by
    rw [← hb, h_157]
  exact ⟨_, candidate_of_prime_power_window
    (n := 24649) (p := 157) (m := 157) (b := 3633672447450930229697664146357452185622431888741743886588559276113761779129260520114841338060671528773712545383563332529004137495101339361384714852842558498146922295145983530599632196771359410623569187188231825575303077187429270233874102998795424670092668332711983867769411288814791024095464536291310488915155800617005901202894635172103194801) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_26569 : ∃ W, Candidate 26569 W := by
  have hq : Nat.Prime 613496932515337423312883435582822085889570552147239263803680981595092024539877736178225501366218399132375043681864038029900965838788566013677561248129217101561857 := by
    refine prime_of_literal_certificate 646760610014142529101139512347853926853371863948988193256304480067984312329433563 268 3 613496932515337423312883435582822085889570552147239263803680981595092024539877736178225501366218399132375043681864038029900965838788566013677561248129217101561857 306748466257668711656441717791411042944785276073619631901840490797546012269938868089112750683109199566187521840932019014950482919394283006838780624064608550780928
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_163 : (163 ^ 162 : ℕ).divisors.card = 163 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 163)]
  have hb : (163 ^ 162 : ℕ) = 23680557002902324165114074221248123320355742374530982153393531576850953432277666445817891178835217986681530719737487448700001524688339429318813414688259636246251743035220385740079561758675071429359709414254397110806524034636256567807243905441004351322736401032014717640636555069535830684990163820809414613305981450940006123624532569068600231702613821842436169 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (23680557002902324165114074221248123320355742374530982153393531576850953432277666445817891178835217986681530719737487448700001524688339429318813414688259636246251743035220385740079561758675071429359709414254397110806524034636256567807243905441004351322736401032014717640636555069535830684990163820809414613305981450940006123624532569068600231702613821842436169 : ℕ).divisors.card = 163 := by
    rw [← hb, h_163]
  exact ⟨_, candidate_of_prime_power_window
    (n := 26569) (p := 163) (m := 163) (b := 23680557002902324165114074221248123320355742374530982153393531576850953432277666445817891178835217986681530719737487448700001524688339429318813414688259636246251743035220385740079561758675071429359709414254397110806524034636256567807243905441004351322736401032014717640636555069535830684990163820809414613305981450940006123624532569068600231702613821842436169) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_27889 : ∃ W, Candidate 27889 W := by
  have hq : Nat.Prime 5988023952095808383233532934131736526946107784431137724550898203592814371257485054721067516456995177871411748928086910728328682670714696885470213490714537464420106241 := by
    refine prime_of_literal_certificate 49317917024843390832469002859608996106427588802247883374241032115962501361198351590 275 3 5988023952095808383233532934131736526946107784431137724550898203592814371257485054721067516456995177871411748928086910728328682670714696885470213490714537464420106241 2994011976047904191616766467065868263473053892215568862275449101796407185628742527360533758228497588935705874464043455364164341335357348442735106745357268732210053120
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_167 : (167 ^ 166 : ℕ).divisors.card = 167 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 167)]
  have hb : (167 ^ 166 : ℕ) = 935263984086346543310284178543086254953102744127416793829713514745061275157947900399376032691673926550265926737052884180370604890321745993166120129546696155234815610909221333722635892336006738143595191238703269483941230910334243447118769316740434381161385642955117589368945507331406949440118794231302502449814253621474367727763595473927381224894956975040517680174607569 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (935263984086346543310284178543086254953102744127416793829713514745061275157947900399376032691673926550265926737052884180370604890321745993166120129546696155234815610909221333722635892336006738143595191238703269483941230910334243447118769316740434381161385642955117589368945507331406949440118794231302502449814253621474367727763595473927381224894956975040517680174607569 : ℕ).divisors.card = 167 := by
    rw [← hb, h_167]
  exact ⟨_, candidate_of_prime_power_window
    (n := 27889) (p := 167) (m := 167) (b := 935263984086346543310284178543086254953102744127416793829713514745061275157947900399376032691673926550265926737052884180370604890321745993166120129546696155234815610909221333722635892336006738143595191238703269483941230910334243447118769316740434381161385642955117589368945507331406949440118794231302502449814253621474367727763595473927381224894956975040517680174607569) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_29929 : ∃ W, Candidate 29929 W := by
  have hq : Nat.Prime 5780346820809248554913294797687861271676300578034682080924855491329479768786127167685867695036818996034693683600022453417633373517503845013679265137414425593919244660113409 := by
    refine prime_of_literal_certificate 46491668980021937483191403300864242852315567027046810216640243199996261556855833868797 285 3 5780346820809248554913294797687861271676300578034682080924855491329479768786127167685867695036818996034693683600022453417633373517503845013679265137414425593919244660113409 2890173410404624277456647398843930635838150289017341040462427745664739884393063583842933847518409498017346841800011226708816686758751922506839632568707212796959622330056704
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_173 : (173 ^ 172 : ℕ).divisors.card = 173 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 173)]
  have hb : (173 ^ 172 : ℕ) = 8788803166589542710790769979440700658745525896536278004532966815897730325415894945138887878402546567860149675029188413251742365328521427079688635259826961084017202512755637111315533940803118753281861706061817796049518483903692612387776267152541850027291094190764892297931313964564133910127351377865080162852086594849991488083674505343044479573788077116080877152049604428742512226905521 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (8788803166589542710790769979440700658745525896536278004532966815897730325415894945138887878402546567860149675029188413251742365328521427079688635259826961084017202512755637111315533940803118753281861706061817796049518483903692612387776267152541850027291094190764892297931313964564133910127351377865080162852086594849991488083674505343044479573788077116080877152049604428742512226905521 : ℕ).divisors.card = 173 := by
    rw [← hb, h_173]
  exact ⟨_, candidate_of_prime_power_window
    (n := 29929) (p := 173) (m := 173) (b := 8788803166589542710790769979440700658745525896536278004532966815897730325415894945138887878402546567860149675029188413251742365328521427079688635259826961084017202512755637111315533940803118753281861706061817796049518483903692612387776267152541850027291094190764892297931313964564133910127351377865080162852086594849991488083674505343044479573788077116080877152049604428742512226905521) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_32041 : ∃ W, Candidate 32041 W := by
  have hq : Nat.Prime 5586592178770949720670391061452513966480446927374301675977653631284916201117318435754237504756359173340652278504357651837704838708478861074269127554757760099122290593882200604673 := by
    refine prime_of_literal_certificate 43880165052940572541638185072503022507041032513961560358538986522342840265668968549364377 295 5 5586592178770949720670391061452513966480446927374301675977653631284916201117318435754237504756359173340652278504357651837704838708478861074269127554757760099122290593882200604673 2793296089385474860335195530726256983240223463687150837988826815642458100558659217877118752378179586670326139252178825918852419354239430537134563777378880049561145296941100302336
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_179 : (179 ^ 178 : ℕ).divisors.card = 179 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 179)]
  have hb : (179 ^ 178 : ℕ) = 101821505578260144044375532571845797417688026771929989128650828341345620815548201819205848874348415675773337818453273439419954260760137837192797231746673589181903683688115682608769187561706044984446860181243015042528903289960012253667695439551948486565791551399784246666942973063748110223975537827496028356114368616456329386384972851096725014358376647287070767909089672919870141986619867882696459933161 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (101821505578260144044375532571845797417688026771929989128650828341345620815548201819205848874348415675773337818453273439419954260760137837192797231746673589181903683688115682608769187561706044984446860181243015042528903289960012253667695439551948486565791551399784246666942973063748110223975537827496028356114368616456329386384972851096725014358376647287070767909089672919870141986619867882696459933161 : ℕ).divisors.card = 179 := by
    rw [← hb, h_179]
  exact ⟨_, candidate_of_prime_power_window
    (n := 32041) (p := 179) (m := 179) (b := 101821505578260144044375532571845797417688026771929989128650828341345620815548201819205848874348415675773337818453273439419954260760137837192797231746673589181903683688115682608769187561706044984446860181243015042528903289960012253667695439551948486565791551399784246666942973063748110223975537827496028356114368616456329386384972851096725014358376647287070767909089672919870141986619867882696459933161) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_32761 : ∃ W, Candidate 32761 W := by
  have hq : Nat.Prime 552486187845303867403314917127071823204419889502762430939226519337016574585635359116022185510895932151536430715444222418294352017209297573602685492991310654815720857140925877452801 := by
    refine prime_of_literal_certificate 542441266883726690949809055799588468837040388121486139791331394164321022621184072537027475 298 3 552486187845303867403314917127071823204419889502762430939226519337016574585635359116022185510895932151536430715444222418294352017209297573602685492991310654815720857140925877452801 276243093922651933701657458563535911602209944751381215469613259668508287292817679558011092755447966075768215357722111209147176008604648786801342746495655327407860428570462938726400
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_181 : (181 ^ 180 : ℕ).divisors.card = 181 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 181)]
  have hb : (181 ^ 180 : ℕ) = 24107017128181237122204519324015827051397030030385574073441480651726385434983594477564983743419705943305285842345470839724536513449351987871090666147262349485059696535676771654581599077631604776678561697416246596742471729662536872512337197909605218286046777803144065603187293117611213157060851797604891022966687609734591441949299709791547517992687576344701595199874304013336200715839335475811258106759116401 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (24107017128181237122204519324015827051397030030385574073441480651726385434983594477564983743419705943305285842345470839724536513449351987871090666147262349485059696535676771654581599077631604776678561697416246596742471729662536872512337197909605218286046777803144065603187293117611213157060851797604891022966687609734591441949299709791547517992687576344701595199874304013336200715839335475811258106759116401 : ℕ).divisors.card = 181 := by
    rw [← hb, h_181]
  exact ⟨_, candidate_of_prime_power_window
    (n := 32761) (p := 181) (m := 181) (b := 24107017128181237122204519324015827051397030030385574073441480651726385434983594477564983743419705943305285842345470839724536513449351987871090666147262349485059696535676771654581599077631604776678561697416246596742471729662536872512337197909605218286046777803144065603187293117611213157060851797604891022966687609734591441949299709791547517992687576344701595199874304013336200715839335475811258106759116401) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_36481 : ∃ W, Candidate 36481 W := by
  have hq : Nat.Prime 5235602094240837696335078534031413612565445026178010471204188481675392670157068062827225130896242655080998569254306992508943994762721337187100409594721865860722603678736224250281067838177281 := by
    refine prime_of_literal_certificate 39218231243494855096593502943318756606617996555343944011201302231291168809834552037584377780480 315 7 5235602094240837696335078534031413612565445026178010471204188481675392670157068062827225130896242655080998569254306992508943994762721337187100409594721865860722603678736224250281067838177281 2617801047120418848167539267015706806282722513089005235602094240837696335078534031413612565448121327540499284627153496254471997381360668593550204797360932930361301839368112125140533919088640
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_191 : (191 ^ 190 : ℕ).divisors.card = 191 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 191)]
  have hb : (191 ^ 190 : ℕ) = 24908052765704460579731337554872083731543285131031206455145554337348142937735527827755397474260411302735452857016594763623101658155049859308194961973217875476524998293776536369109698255891056706998346581087803125885099108306744187902903960885219296887922101720576318063296573801396860875974812066397451380320464548767527609927348444637822143919324824237409735150937852166688683721596890546172703942157653181950163812144470389388681601 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (24908052765704460579731337554872083731543285131031206455145554337348142937735527827755397474260411302735452857016594763623101658155049859308194961973217875476524998293776536369109698255891056706998346581087803125885099108306744187902903960885219296887922101720576318063296573801396860875974812066397451380320464548767527609927348444637822143919324824237409735150937852166688683721596890546172703942157653181950163812144470389388681601 : ℕ).divisors.card = 191 := by
    rw [← hb, h_191]
  exact ⟨_, candidate_of_prime_power_window
    (n := 36481) (p := 191) (m := 191) (b := 24908052765704460579731337554872083731543285131031206455145554337348142937735527827755397474260411302735452857016594763623101658155049859308194961973217875476524998293776536369109698255891056706998346581087803125885099108306744187902903960885219296887922101720576318063296573801396860875974812066397451380320464548767527609927348444637822143919324824237409735150937852166688683721596890546172703942157653181950163812144470389388681601) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_37249 : ∃ W, Candidate 37249 W := by
  have hq : Nat.Prime 518134715025906735751295336787564766839378238341968911917098445595854922279792746113989637306045519131154640992759661497846239886961358530795922942950638584104600641082816550528317657622511617 := by
    refine prime_of_literal_certificate 485147808776393609031694239778101198954924698320640758169653414907811738515440378185143533424082 318 5 518134715025906735751295336787564766839378238341968911917098445595854922279792746113989637306045519131154640992759661497846239886961358530795922942950638584104600641082816550528317657622511617 259067357512953367875647668393782383419689119170984455958549222797927461139896373056994818653022759565577320496379830748923119943480679265397961471475319292052300320541408275264158828811255808
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_193 : (193 ^ 192 : ℕ).divisors.card = 193 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 193)]
  have hb : (193 ^ 192 : ℕ) = 6714340004146591017587762961243585860830055828827327610014868119451228780490642429829619430814920208501726505065657731757792449509065304638017747924106518628161889966421827962683230817039607598366799554822870928764692457827965351457144471544554633515092226622599793430930675536031728251386828117302144156810751793602552986677658269718647725365106592968498433845412934404126013239769733862755116047107816428536227602134980614080341031424001 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (6714340004146591017587762961243585860830055828827327610014868119451228780490642429829619430814920208501726505065657731757792449509065304638017747924106518628161889966421827962683230817039607598366799554822870928764692457827965351457144471544554633515092226622599793430930675536031728251386828117302144156810751793602552986677658269718647725365106592968498433845412934404126013239769733862755116047107816428536227602134980614080341031424001 : ℕ).divisors.card = 193 := by
    rw [← hb, h_193]
  exact ⟨_, candidate_of_prime_power_window
    (n := 37249) (p := 193) (m := 193) (b := 6714340004146591017587762961243585860830055828827327610014868119451228780490642429829619430814920208501726505065657731757792449509065304638017747924106518628161889966421827962683230817039607598366799554822870928764692457827965351457144471544554633515092226622599793430930675536031728251386828117302144156810751793602552986677658269718647725365106592968498433845412934404126013239769733862755116047107816428536227602134980614080341031424001) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_38809 : ∃ W, Candidate 38809 W := by
  have hq : Nat.Prime 5076142131979695431472081218274111675126903553299492385786802030456852791878172588832487309644694855270791078184765814946725440674310831074110541340494672274158836618835307312028924520551489208321 := by
    refine prime_of_literal_certificate 37132585300540913127822409691137980408589969374953865135922870033791111014229058133618615938604755 325 3 5076142131979695431472081218274111675126903553299492385786802030456852791878172588832487309644694855270791078184765814946725440674310831074110541340494672274158836618835307312028924520551489208321 2538071065989847715736040609137055837563451776649746192893401015228426395939086294416243654822347427635395539092382907473362720337155415537055270670247336137079418309417653656014462260275744604160
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_197 : (197 ^ 196 : ℕ).divisors.card = 197 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 197)]
  have hb : (197 ^ 196 : ℕ) = 519254570225523719323151985830793901054396599371859627860795074977686427814401700096463027759646618741642309820836151352149817342226018565627137421472486751285103389376037668915539674849142994409967411107759874777221674774156772690426490576956411738057576914629249571805807765333448262258805890122411396258222974187380332988082154939965337773585567170358615409949547396953344131957600914332089215343293447856278669554518173175664903051171090796983921 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (519254570225523719323151985830793901054396599371859627860795074977686427814401700096463027759646618741642309820836151352149817342226018565627137421472486751285103389376037668915539674849142994409967411107759874777221674774156772690426490576956411738057576914629249571805807765333448262258805890122411396258222974187380332988082154939965337773585567170358615409949547396953344131957600914332089215343293447856278669554518173175664903051171090796983921 : ℕ).divisors.card = 197 := by
    rw [← hb, h_197]
  exact ⟨_, candidate_of_prime_power_window
    (n := 38809) (p := 197) (m := 197) (b := 519254570225523719323151985830793901054396599371859627860795074977686427814401700096463027759646618741642309820836151352149817342226018565627137421472486751285103389376037668915539674849142994409967411107759874777221674774156772690426490576956411738057576914629249571805807765333448262258805890122411396258222974187380332988082154939965337773585567170358615409949547396953344131957600914332089215343293447856278669554518173175664903051171090796983921) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_39601 : ∃ W, Candidate 39601 W := by
  have hq : Nat.Prime 502512562814070351758793969849246231155778894472361809045226130653266331658291457286432160804020148193730499657268237064589066873710764623237254658169913546564804577889257265139141417349574714982401 := by
    refine prime_of_literal_certificate 459492418605939691343028562132800385709310550682532125111608379186987994334367113839376089190018950 328 7 502512562814070351758793969849246231155778894472361809045226130653266331658291457286432160804020148193730499657268237064589066873710764623237254658169913546564804577889257265139141417349574714982401 251256281407035175879396984924623115577889447236180904522613065326633165829145728643216080402010074096865249828634118532294533436855382311618627329084956773282402288944628632569570708674787357491200
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_199 : (199 ^ 198 : ℕ).divisors.card = 199 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 199)]
  have hb : (199 ^ 198 : ℕ) = 148904947948331262236564791450917268830904244397996072835843493573706851967966673272919245192689181513777136409589472821325747978297661001104264640047921194581880279365813819155273326434293664911539063784625314201163331108515986028005411794242970718959306886289307638240403150058382103123962660667815082317187961962104346082252028416304173355348417828376975391917463353358884780094348059242358592908924164896066057628761391455074793345463950150215212080401 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (148904947948331262236564791450917268830904244397996072835843493573706851967966673272919245192689181513777136409589472821325747978297661001104264640047921194581880279365813819155273326434293664911539063784625314201163331108515986028005411794242970718959306886289307638240403150058382103123962660667815082317187961962104346082252028416304173355348417828376975391917463353358884780094348059242358592908924164896066057628761391455074793345463950150215212080401 : ℕ).divisors.card = 199 := by
    rw [← hb, h_199]
  exact ⟨_, candidate_of_prime_power_window
    (n := 39601) (p := 199) (m := 199) (b := 148904947948331262236564791450917268830904244397996072835843493573706851967966673272919245192689181513777136409589472821325747978297661001104264640047921194581880279365813819155273326434293664911539063784625314201163331108515986028005411794242970718959306886289307638240403150058382103123962660667815082317187961962104346082252028416304173355348417828376975391917463353358884780094348059242358592908924164896066057628761391455074793345463950150215212080401) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_44521 : ∃ W, Candidate 44521 W := by
  have hq : Nat.Prime 473933649289099526066350710900473933649289099526066350710900473933649289099526066350710900473933649289540125035760522979910209762817306536848190605337136667349775495879956727494452487217179282277213403338506241 := by
    refine prime_of_literal_certificate 413284443238705813951459242221539740341660194875273740222488274317604041766392927730414954401593693611270 348 3 473933649289099526066350710900473933649289099526066350710900473933649289099526066350710900473933649289540125035760522979910209762817306536848190605337136667349775495879956727494452487217179282277213403338506241 236966824644549763033175355450236966824644549763033175355450236966824644549763033175355450236966824644770062517880261489955104881408653268424095302668568333674887747939978363747226243608589641138606701669253120
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_211 : (211 ^ 210 : ℕ).divisors.card = 211 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 211)]
  have hb : (211 ^ 210 : ℕ) = 125694308341297282320368110774308278121960073809023932833874979696260804930013602628603428196592022173097518220945474926498311903814484645573145269605168739526912262324902001228080403935428054563461256188331490508523378414251305517844772940538252560019283468869233718775263423144452474626282244453195619130423075983435571759668424027958244151934931613521468541194046814125616672513518078233656377395231949590909756456892313015884753766876643092705140473795289565160513283924097801578338601 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (125694308341297282320368110774308278121960073809023932833874979696260804930013602628603428196592022173097518220945474926498311903814484645573145269605168739526912262324902001228080403935428054563461256188331490508523378414251305517844772940538252560019283468869233718775263423144452474626282244453195619130423075983435571759668424027958244151934931613521468541194046814125616672513518078233656377395231949590909756456892313015884753766876643092705140473795289565160513283924097801578338601 : ℕ).divisors.card = 211 := by
    rw [← hb, h_211]
  exact ⟨_, candidate_of_prime_power_window
    (n := 44521) (p := 211) (m := 211) (b := 125694308341297282320368110774308278121960073809023932833874979696260804930013602628603428196592022173097518220945474926498311903814484645573145269605168739526912262324902001228080403935428054563461256188331490508523378414251305517844772940538252560019283468869233718775263423144452474626282244453195619130423075983435571759668424027958244151934931613521468541194046814125616672513518078233656377395231949590909756456892313015884753766876643092705140473795289565160513283924097801578338601) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_49729 : ∃ W, Candidate 49729 W := by
  have hq : Nat.Prime 448430493273542600896860986547085201793721973094170403587443946188340807174887892376681614349775784753363228871036680337245650339683778690804150060374214652846040112030321799776458907027896946995696256738071213860089495553 := by
    refine prime_of_literal_certificate 372929498319099523534723034284552694808593463977603139094472576710202566979536166644919850382510939422303360321 368 5 448430493273542600896860986547085201793721973094170403587443946188340807174887892376681614349775784753363228871036680337245650339683778690804150060374214652846040112030321799776458907027896946995696256738071213860089495553 224215246636771300448430493273542600896860986547085201793721973094170403587443946188340807174887892376681614435518340168622825169841889345402075030187107326423020056015160899888229453513948473497848128369035606930044747776
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_223 : (223 ^ 222 : ℕ).divisors.card = 223 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 223)]
  have hb : (223 ^ 222 : ℕ) = 210707307081867852801855603272940758233773279406091717971133071743175034435150137653891099475399115248825321143127449578055820619995074293539866841767702831507789404440288670868933141710971069401729227318802030264542291648012570547095729608498249077092724986565394026996633255952427289097877613574864472307926187547715962884098421956000266719596516584364294536164590001898088933766244991173782203553307718566643075791687622697824392053596269502778187337287026571505566856287241088716029088201288558054896476919376925870529 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (210707307081867852801855603272940758233773279406091717971133071743175034435150137653891099475399115248825321143127449578055820619995074293539866841767702831507789404440288670868933141710971069401729227318802030264542291648012570547095729608498249077092724986565394026996633255952427289097877613574864472307926187547715962884098421956000266719596516584364294536164590001898088933766244991173782203553307718566643075791687622697824392053596269502778187337287026571505566856287241088716029088201288558054896476919376925870529 : ℕ).divisors.card = 223 := by
    rw [← hb, h_223]
  exact ⟨_, candidate_of_prime_power_window
    (n := 49729) (p := 223) (m := 223) (b := 210707307081867852801855603272940758233773279406091717971133071743175034435150137653891099475399115248825321143127449578055820619995074293539866841767702831507789404440288670868933141710971069401729227318802030264542291648012570547095729608498249077092724986565394026996633255952427289097877613574864472307926187547715962884098421956000266719596516584364294536164590001898088933766244991173782203553307718566643075791687622697824392053596269502778187337287026571505566856287241088716029088201288558054896476919376925870529) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_51529 : ∃ W, Candidate 51529 W := by
  have hq : Nat.Prime 4405286343612334801762114537444933920704845814977973568281938325991189427312775330396475770925110132158590308377904998977505056545489448871016842907647873011992240737780928035535687822678730127569329178604831433904929529397249 := by
    refine prime_of_literal_certificate 57243445846062220366356853417851907311616425156253785805387792267604055917150719412043727034209760112316663904136 374 7 4405286343612334801762114537444933920704845814977973568281938325991189427312775330396475770925110132158590308377904998977505056545489448871016842907647873011992240737780928035535687822678730127569329178604831433904929529397249 2202643171806167400881057268722466960352422907488986784140969162995594713656387665198237885462555066079295154188952499488752528272744724435508421453823936505996120368890464017767843911339365063784664589302415716952464764698624
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_227 : (227 ^ 226 : ℕ).divisors.card = 227 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 227)]
  have hb : (227 ^ 226 : ℕ) = 28963012096289516369583873073770268092632717326846938832129321374240982333095058403127492596295099901420345190909825821925302805668434036390691001131564602125308224496256843429974641583272124771283680638110353519985850949537549020717479766513826014959218432088894101031753199795665830741221444591600693282192351607032847502622737377350554925016885442920034482506831581418715488935782525452270201855385279429482044364909879911693300904577951315414278396028124861797835098321510560893042616606369160716734351113408530570789984065279689 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (28963012096289516369583873073770268092632717326846938832129321374240982333095058403127492596295099901420345190909825821925302805668434036390691001131564602125308224496256843429974641583272124771283680638110353519985850949537549020717479766513826014959218432088894101031753199795665830741221444591600693282192351607032847502622737377350554925016885442920034482506831581418715488935782525452270201855385279429482044364909879911693300904577951315414278396028124861797835098321510560893042616606369160716734351113408530570789984065279689 : ℕ).divisors.card = 227 := by
    rw [← hb, h_227]
  exact ⟨_, candidate_of_prime_power_window
    (n := 51529) (p := 227) (m := 227) (b := 28963012096289516369583873073770268092632717326846938832129321374240982333095058403127492596295099901420345190909825821925302805668434036390691001131564602125308224496256843429974641583272124771283680638110353519985850949537549020717479766513826014959218432088894101031753199795665830741221444591600693282192351607032847502622737377350554925016885442920034482506831581418715488935782525452270201855385279429482044364909879911693300904577951315414278396028124861797835098321510560893042616606369160716734351113408530570789984065279689) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_52441 : ∃ W, Candidate 52441 W := by
  have hq : Nat.Prime 436681222707423580786026200873362445414847161572052401746724890829694323144104803493449781659388646288209606988159246386590952751727173756557719336745130330025055084462143269943982000994263485104978503895168011827622414605352961 := by
    refine prime_of_literal_certificate 354646894297383297575409544919551936674042808691856151141458210828223818045666302034222872182467673184931296568045 378 13 436681222707423580786026200873362445414847161572052401746724890829694323144104803493449781659388646288209606988159246386590952751727173756557719336745130330025055084462143269943982000994263485104978503895168011827622414605352961 218340611353711790393013100436681222707423580786026200873362445414847161572052401746724890829694323144104803494079623193295476375863586878278859668372565165012527542231071634971991000497131742552489251947584005913811207302676480
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_229 : (229 ^ 228 : ℕ).divisors.card = 229 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 229)]
  have hb : (229 ^ 228 : ℕ) = 11027827737396826905271988493187071741269442999081384483795546101382367349978503738668941610558421019179111607101121472540118008392839753059583953642416206646535722048886559959919462507644399319427981917897993476293224351177614931051620231730398395810661182751015634530443548499619830294330624708177232487809820278151970783604146170031757760961733041530180280491507574810007732382343029582368906714574925063107412639744643010471421575987264432884460743802606026190670657722247155916510755572631313898090972652464766360539967207779338651761 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (11027827737396826905271988493187071741269442999081384483795546101382367349978503738668941610558421019179111607101121472540118008392839753059583953642416206646535722048886559959919462507644399319427981917897993476293224351177614931051620231730398395810661182751015634530443548499619830294330624708177232487809820278151970783604146170031757760961733041530180280491507574810007732382343029582368906714574925063107412639744643010471421575987264432884460743802606026190670657722247155916510755572631313898090972652464766360539967207779338651761 : ℕ).divisors.card = 229 := by
    rw [← hb, h_229]
  exact ⟨_, candidate_of_prime_power_window
    (n := 52441) (p := 229) (m := 229) (b := 11027827737396826905271988493187071741269442999081384483795546101382367349978503738668941610558421019179111607101121472540118008392839753059583953642416206646535722048886559959919462507644399319427981917897993476293224351177614931051620231730398395810661182751015634530443548499619830294330624708177232487809820278151970783604146170031757760961733041530180280491507574810007732382343029582368906714574925063107412639744643010471421575987264432884460743802606026190670657722247155916510755572631313898090972652464766360539967207779338651761) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_54289 : ∃ W, Candidate 54289 W := by
  have hq : Nat.Prime 4291845493562231759656652360515021459227467811158798283261802575107296137339055793991416309012875536480686695278987081824881257705296553622749479884751703725908677688122653407568016256722427191359504969367961404595916505100213813249 := by
    refine prime_of_literal_certificate 54462271187031099211888938966320676970463923813328231364936916764795637293761791286103163713643439618662330280209464 384 13 4291845493562231759656652360515021459227467811158798283261802575107296137339055793991416309012875536480686695278987081824881257705296553622749479884751703725908677688122653407568016256722427191359504969367961404595916505100213813249 2145922746781115879828326180257510729613733905579399141630901287553648068669527896995708154506437768240343347639493540912440628852648276811374739942375851862954338844061326703784008128361213595679752484683980702297958252550106906624
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_233 : (233 ^ 232 : ℕ).divisors.card = 233 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 233)]
  have hb : (233 ^ 232 : ℕ) = 1684898245429031693407893662544711834428069581957149478826959712603512827821677562478991350375466805578860904815367975675492700114716300647160240733473229237226998292909261916238135519252141311347761503887929610543552732218769300147672293535298220767564074979777434229685719666843094731809575498153257139121123079829518811197835316622904842824739501449979344730889687857996547720378235512413376916871041233382845935120489831582815010023815537251869469321598221739542542666485279744235015154189271151611989557440576953619176918241355969982777846359361 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (1684898245429031693407893662544711834428069581957149478826959712603512827821677562478991350375466805578860904815367975675492700114716300647160240733473229237226998292909261916238135519252141311347761503887929610543552732218769300147672293535298220767564074979777434229685719666843094731809575498153257139121123079829518811197835316622904842824739501449979344730889687857996547720378235512413376916871041233382845935120489831582815010023815537251869469321598221739542542666485279744235015154189271151611989557440576953619176918241355969982777846359361 : ℕ).divisors.card = 233 := by
    rw [← hb, h_233]
  exact ⟨_, candidate_of_prime_power_window
    (n := 54289) (p := 233) (m := 233) (b := 1684898245429031693407893662544711834428069581957149478826959712603512827821677562478991350375466805578860904815367975675492700114716300647160240733473229237226998292909261916238135519252141311347761503887929610543552732218769300147672293535298220767564074979777434229685719666843094731809575498153257139121123079829518811197835316622904842824739501449979344730889687857996547720378235512413376916871041233382845935120489831582815010023815537251869469321598221739542542666485279744235015154189271151611989557440576953619176918241355969982777846359361) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_57121 : ∃ W, Candidate 57121 W := by
  have hq : Nat.Prime 4184100418410041841004184100418410041841004184100418410041841004184100418410041841004184100418410041841004184100418413227453190954001653029759364522202196702044994265370512100218239916522575494760427493259669130338119346002119796753170433 := by
    refine prime_of_literal_certificate 51850603044007608673714217684168727666212139809858287738748290428042394618881150993977335354336597113413322744871022199 394 5 4184100418410041841004184100418410041841004184100418410041841004184100418410041841004184100418410041841004184100418413227453190954001653029759364522202196702044994265370512100218239916522575494760427493259669130338119346002119796753170433 2092050209205020920502092050209205020920502092050209205020920502092050209205020920502092050209205020920502092050209206613726595477000826514879682261101098351022497132685256050109119958261287747380213746629834565169059673001059898376585216
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_239 : (239 ^ 238 : ℕ).divisors.card = 239 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 239)]
  have hb : (239 ^ 238 : ℕ) = 114472304433347447312347713549993130539414506695635269284751889337470649861303418402019628331589499350838648975361978437288733206039568360101580037625608782015246794133534584982098858911359619961344035061994310140443063384525194192079889533852663899226645506380212153071394765211436251724703521353257514141872464173009618517698352512140291187573612976401924511513528772192429602203347031550516697290243507154357323250208234217936827990297984722039150293434580046266749800366199127001536190372255728486200201377564846103099301845423552176588066093136315336656281971681 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (114472304433347447312347713549993130539414506695635269284751889337470649861303418402019628331589499350838648975361978437288733206039568360101580037625608782015246794133534584982098858911359619961344035061994310140443063384525194192079889533852663899226645506380212153071394765211436251724703521353257514141872464173009618517698352512140291187573612976401924511513528772192429602203347031550516697290243507154357323250208234217936827990297984722039150293434580046266749800366199127001536190372255728486200201377564846103099301845423552176588066093136315336656281971681 : ℕ).divisors.card = 239 := by
    rw [← hb, h_239]
  exact ⟨_, candidate_of_prime_power_window
    (n := 57121) (p := 239) (m := 239) (b := 114472304433347447312347713549993130539414506695635269284751889337470649861303418402019628331589499350838648975361978437288733206039568360101580037625608782015246794133534584982098858911359619961344035061994310140443063384525194192079889533852663899226645506380212153071394765211436251724703521353257514141872464173009618517698352512140291187573612976401924511513528772192429602203347031550516697290243507154357323250208234217936827990297984722039150293434580046266749800366199127001536190372255728486200201377564846103099301845423552176588066093136315336656281971681) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_58081 : ∃ W, Candidate 58081 W := by
  have hq : Nat.Prime 414937759336099585062240663900414937759336099585062240663900414937759336099585062240663900414937759336099585062240664285269726963390242778770646368678466905111664816520645924516906230571986611736009785007118628839534616593867982234695237633 := by
    refine prime_of_literal_certificate 321376922394134296499421629318369447931138522161725383028030119613644510215575598743791056786474240407307679876145599264 398 5 414937759336099585062240663900414937759336099585062240663900414937759336099585062240663900414937759336099585062240664285269726963390242778770646368678466905111664816520645924516906230571986611736009785007118628839534616593867982234695237633 207468879668049792531120331950207468879668049792531120331950207468879668049792531120331950207468879668049792531120332142634863481695121389385323184339233452555832408260322962258453115285993305868004892503559314419767308296933991117347618816
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_241 : (241 ^ 240 : ℕ).divisors.card = 241 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 241)]
  have hb : (241 ^ 240 : ℕ) = 48315916046584005908882600721131291928322765454833652940240603566118052178808765235389252166517469222440141964972289637103690699539323285554697438804353816028455215937506946348746707518721542734056303107917605303411023731097887175326501020878627313396681877427636137940995758225366339510450158939492745126768295217712100006884640303343951729873896705580807800745678369434043110155966080630214322159341023772058835195041387123090528477021953685521135543958225131861306156344293646083933466663800306324749592249996203202219011885006295276530041683307836314153616449836345601 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (48315916046584005908882600721131291928322765454833652940240603566118052178808765235389252166517469222440141964972289637103690699539323285554697438804353816028455215937506946348746707518721542734056303107917605303411023731097887175326501020878627313396681877427636137940995758225366339510450158939492745126768295217712100006884640303343951729873896705580807800745678369434043110155966080630214322159341023772058835195041387123090528477021953685521135543958225131861306156344293646083933466663800306324749592249996203202219011885006295276530041683307836314153616449836345601 : ℕ).divisors.card = 241 := by
    rw [← hb, h_241]
  exact ⟨_, candidate_of_prime_power_window
    (n := 58081) (p := 241) (m := 241) (b := 48315916046584005908882600721131291928322765454833652940240603566118052178808765235389252166517469222440141964972289637103690699539323285554697438804353816028455215937506946348746707518721542734056303107917605303411023731097887175326501020878627313396681877427636137940995758225366339510450158939492745126768295217712100006884640303343951729873896705580807800745678369434043110155966080630214322159341023772058835195041387123090528477021953685521135543958225131861306156344293646083933466663800306324749592249996203202219011885006295276530041683307836314153616449836345601) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_63001 : ∃ W, Candidate 63001 W := by
  have hq : Nat.Prime 3984063745019920318725099601593625498007968127490039840637450199203187250996015936254980079681274900398406374501992031872530227238972746321695142692155823818642228676820259305238295381639037526268647521128644531820195657663111631113878102599666761729 := by
    refine prime_of_literal_certificate 47084512473170286053272634964127278089427193472798149023629152109146620890676624129248171307409699542990848404569642177619971 414 7 3984063745019920318725099601593625498007968127490039840637450199203187250996015936254980079681274900398406374501992031872530227238972746321695142692155823818642228676820259305238295381639037526268647521128644531820195657663111631113878102599666761729 1992031872509960159362549800796812749003984063745019920318725099601593625498007968127490039840637450199203187250996015936265113619486373160847571346077911909321114338410129652619147690819518763134323760564322265910097828831555815556939051299833380864
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_251 : (251 ^ 250 : ℕ).divisors.card = 251 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 251)]
  have hb : (251 ^ 250 : ℕ) = 828763031367971092083283092302335775965017107625243770518314787523220377547174051055272903953396695223983557528636645384343865040000927494948447117964834128107764436342187808457465370367203117118648204869534350961990200013410861598972027359044339953070873741979978401566928126765456665174360606210657609246501006327777758546792685569356071737076304214701497309956108992092639877939024000771267960237187118888839638163565314393201976282187220061550562312589284386074784332448887762219778577442526925586058957090955909607446911964468336559254085193796231464982618066823561099821683814188840009757875001 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (828763031367971092083283092302335775965017107625243770518314787523220377547174051055272903953396695223983557528636645384343865040000927494948447117964834128107764436342187808457465370367203117118648204869534350961990200013410861598972027359044339953070873741979978401566928126765456665174360606210657609246501006327777758546792685569356071737076304214701497309956108992092639877939024000771267960237187118888839638163565314393201976282187220061550562312589284386074784332448887762219778577442526925586058957090955909607446911964468336559254085193796231464982618066823561099821683814188840009757875001 : ℕ).divisors.card = 251 := by
    rw [← hb, h_251]
  exact ⟨_, candidate_of_prime_power_window
    (n := 63001) (p := 251) (m := 251) (b := 828763031367971092083283092302335775965017107625243770518314787523220377547174051055272903953396695223983557528636645384343865040000927494948447117964834128107764436342187808457465370367203117118648204869534350961990200013410861598972027359044339953070873741979978401566928126765456665174360606210657609246501006327777758546792685569356071737076304214701497309956108992092639877939024000771267960237187118888839638163565314393201976282187220061550562312589284386074784332448887762219778577442526925586058957090955909607446911964468336559254085193796231464982618066823561099821683814188840009757875001) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_66049 : ∃ W, Candidate 66049 W := by
  have hq : Nat.Prime 3891050583657587548638132295719844357976653696498054474708171206225680933852140077821011673151750972762645914396887159533073933155877483292723205464294986089784371015381908869588530320871391041764043565187964324403091280108132745385625697440424953693339649 := by
    refine prime_of_literal_certificate 44907483549541516443380013436268645125722829377706770598746493416356858902145521706443378367278067946295533459793668632138225814 424 11 3891050583657587548638132295719844357976653696498054474708171206225680933852140077821011673151750972762645914396887159533073933155877483292723205464294986089784371015381908869588530320871391041764043565187964324403091280108132745385625697440424953693339649 1945525291828793774319066147859922178988326848249027237354085603112840466926070038910505836575875486381322957198443579766536966577938741646361602732147493044892185507690954434794265160435695520882021782593982162201545640054066372692812848720212476846669824
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_257 : (257 ^ 256 : ℕ).divisors.card = 257 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 257)]
  have hb : (257 ^ 256 : ℕ) = 87675766792414148425632607961647411637814317636126696665172312124929271976642276161675284337327900580233534040238553536816309319727987519794521096020389309057720657511742309477759540210033005162448210264781274497985917060651272319092081229378732429156065626810809740108630975436948627807343152098564474666902737210718794624276944929743190080232679196795124944044645327374401198218552683971143898797994954752274761550957606285384726234555408865297477251526420390330317820663932491219771762298938451082038919514520676245011323311842855235568321559703416224989772068559142958423376181519687223872998721898330536032665601 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (87675766792414148425632607961647411637814317636126696665172312124929271976642276161675284337327900580233534040238553536816309319727987519794521096020389309057720657511742309477759540210033005162448210264781274497985917060651272319092081229378732429156065626810809740108630975436948627807343152098564474666902737210718794624276944929743190080232679196795124944044645327374401198218552683971143898797994954752274761550957606285384726234555408865297477251526420390330317820663932491219771762298938451082038919514520676245011323311842855235568321559703416224989772068559142958423376181519687223872998721898330536032665601 : ℕ).divisors.card = 257 := by
    rw [← hb, h_257]
  exact ⟨_, candidate_of_prime_power_window
    (n := 66049) (p := 257) (m := 257) (b := 87675766792414148425632607961647411637814317636126696665172312124929271976642276161675284337327900580233534040238553536816309319727987519794521096020389309057720657511742309477759540210033005162448210264781274497985917060651272319092081229378732429156065626810809740108630975436948627807343152098564474666902737210718794624276944929743190080232679196795124944044645327374401198218552683971143898797994954752274761550957606285384726234555408865297477251526420390330317820663932491219771762298938451082038919514520676245011323311842855235568321559703416224989772068559142958423376181519687223872998721898330536032665601) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_69169 : ∃ W, Candidate 69169 W := by
  have hq : Nat.Prime 3802281368821292775665399239543726235741444866920152091254752851711026615969581749049429657794676806083650190114068441064638783279939228420044972761749850293751753653757541310945380897732675881549937332687229334465199025996147787202392460068642104974644447543297 := by
    refine prime_of_literal_certificate 42854470919350677749037040507370788517818616140649655581176660557285649127596984458753966553255939067690827364421090922274254488297 434 5 3802281368821292775665399239543726235741444866920152091254752851711026615969581749049429657794676806083650190114068441064638783279939228420044972761749850293751753653757541310945380897732675881549937332687229334465199025996147787202392460068642104974644447543297 1901140684410646387832699619771863117870722433460076045627376425855513307984790874524714828897338403041825095057034220532319391639969614210022486380874925146875876826878770655472690448866337940774968666343614667232599512998073893601196230034321052487322223771648
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_263 : (263 ^ 262 : ℕ).divisors.card = 263 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 263)]
  have hb : (263 ^ 262 : ℕ) = 10675939507832102342585858648718648772196900031234673078987238913375928018892851901858448777923945591085908865176041122989210659684188859468761399061561780253634654247601717072144975093051509872160487466813897348239337236265505478701495439274069755467824729794588848989991903693818401667103777041217832922803522709290406772944010544298250885288714897965463437420360733140301938727903443752641978236497105934643791539735336099895965050781980960668913869769852150466999925765445994554896190755504111299784567441348434395363417146307421134745828805857770710719951266042356657489574793950005582969081683019015743882792262008970205800762769 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (10675939507832102342585858648718648772196900031234673078987238913375928018892851901858448777923945591085908865176041122989210659684188859468761399061561780253634654247601717072144975093051509872160487466813897348239337236265505478701495439274069755467824729794588848989991903693818401667103777041217832922803522709290406772944010544298250885288714897965463437420360733140301938727903443752641978236497105934643791539735336099895965050781980960668913869769852150466999925765445994554896190755504111299784567441348434395363417146307421134745828805857770710719951266042356657489574793950005582969081683019015743882792262008970205800762769 : ℕ).divisors.card = 263 := by
    rw [← hb, h_263]
  exact ⟨_, candidate_of_prime_power_window
    (n := 69169) (p := 263) (m := 263) (b := 10675939507832102342585858648718648772196900031234673078987238913375928018892851901858448777923945591085908865176041122989210659684188859468761399061561780253634654247601717072144975093051509872160487466813897348239337236265505478701495439274069755467824729794588848989991903693818401667103777041217832922803522709290406772944010544298250885288714897965463437420360733140301938727903443752641978236497105934643791539735336099895965050781980960668913869769852150466999925765445994554896190755504111299784567441348434395363417146307421134745828805857770710719951266042356657489574793950005582969081683019015743882792262008970205800762769) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_72361 : ∃ W, Candidate 72361 W := by
  have hq : Nat.Prime 3717472118959107806691449814126394052044609665427509293680297397769516728624535315985130111524163568773234200743494423791821561338356397130656902487116323182239997668128296284817888417333582456527436580890504465856128430348930274214109906973045812748379559699693961217 := by
    refine prime_of_literal_certificate 40916610463337985914253970338052238398097322421696602789009721068214617654209771842516747515052538244956318239002769634925828191771963 444 3 3717472118959107806691449814126394052044609665427509293680297397769516728624535315985130111524163568773234200743494423791821561338356397130656902487116323182239997668128296284817888417333582456527436580890504465856128430348930274214109906973045812748379559699693961217 1858736059479553903345724907063197026022304832713754646840148698884758364312267657992565055762081784386617100371747211895910780669178198565328451243558161591119998834064148142408944208666791228263718290445252232928064215174465137107054953486522906374189779849846980608
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_269 : (269 ^ 268 : ℕ).divisors.card = 269 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 269)]
  have hb : (269 ^ 268 : ℕ) = 1491458043496678836390773408094663314109574000487139318899470042739954752649424612128836191648997457283737042300875759900359932597710961963178023467034640308102142237292767719959122170439531928621525956769677269999179184710754502417101480034717878366214433312457419464505483060448838511184601700004628081447328965722214777252964181979744570861119194458379929756874034747271803789202513270179145339921586286005909662818667853560564507533681992279846931196905339505145260835767553528608061808007345683891902762980760863060750147910438939363996817977685704929875130408401787034522688731486414645747360787122007799521788675032779362916363547781866034065841 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (1491458043496678836390773408094663314109574000487139318899470042739954752649424612128836191648997457283737042300875759900359932597710961963178023467034640308102142237292767719959122170439531928621525956769677269999179184710754502417101480034717878366214433312457419464505483060448838511184601700004628081447328965722214777252964181979744570861119194458379929756874034747271803789202513270179145339921586286005909662818667853560564507533681992279846931196905339505145260835767553528608061808007345683891902762980760863060750147910438939363996817977685704929875130408401787034522688731486414645747360787122007799521788675032779362916363547781866034065841 : ℕ).divisors.card = 269 := by
    rw [← hb, h_269]
  exact ⟨_, candidate_of_prime_power_window
    (n := 72361) (p := 269) (m := 269) (b := 1491458043496678836390773408094663314109574000487139318899470042739954752649424612128836191648997457283737042300875759900359932597710961963178023467034640308102142237292767719959122170439531928621525956769677269999179184710754502417101480034717878366214433312457419464505483060448838511184601700004628081447328965722214777252964181979744570861119194458379929756874034747271803789202513270179145339921586286005909662818667853560564507533681992279846931196905339505145260835767553528608061808007345683891902762980760863060750147910438939363996817977685704929875130408401787034522688731486414645747360787122007799521788675032779362916363547781866034065841) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_73441 : ∃ W, Candidate 73441 W := by
  have hq : Nat.Prime 369003690036900369003690036900369003690036900369003690036900369003690036900369003690036900369003690036900369003690036900369003690037804241537830442478059182855062221387879396175098140374292105039599930770051726252057700690709806554210588324222059838903759256138880647169 := by
    refine prime_of_literal_certificate 507683035730531282792173340449079895253144821560718918369170432073327128643100951367020529591749667338249520585412593717483753855465328 447 7 369003690036900369003690036900369003690036900369003690036900369003690036900369003690036900369003690036900369003690036900369003690037804241537830442478059182855062221387879396175098140374292105039599930770051726252057700690709806554210588324222059838903759256138880647169 184501845018450184501845018450184501845018450184501845018450184501845018450184501845018450184501845018450184501845018450184501845018902120768915221239029591427531110693939698087549070187146052519799965385025863126028850345354903277105294162111029919451879628069440323584
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_271 : (271 ^ 270 : ℕ).divisors.card = 271 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 271)]
  have hb : (271 ^ 270 : ℕ) = 797459316379358192070877865519134425210720358128752020027700399477760901922916572954867716496398529147073090569001009024054930975318816331350108458072797950373755684041105569645471498518310480716962517507102167165274216313392138149481651669189919507248427240652974645831442509200060183838459557949326863356584627583608747276988213792606422406746448642616905342268227084236838365922927439081877507709062167747926361334664605443048305620064817480096897513980057941594251922983134076346845340107195598045891396541048509973648000233293513673265060040505754478258166291621199750401366368642372344839732783422020752565647664349688699606059878540934284060949306401 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (797459316379358192070877865519134425210720358128752020027700399477760901922916572954867716496398529147073090569001009024054930975318816331350108458072797950373755684041105569645471498518310480716962517507102167165274216313392138149481651669189919507248427240652974645831442509200060183838459557949326863356584627583608747276988213792606422406746448642616905342268227084236838365922927439081877507709062167747926361334664605443048305620064817480096897513980057941594251922983134076346845340107195598045891396541048509973648000233293513673265060040505754478258166291621199750401366368642372344839732783422020752565647664349688699606059878540934284060949306401 : ℕ).divisors.card = 271 := by
    rw [← hb, h_271]
  exact ⟨_, candidate_of_prime_power_window
    (n := 73441) (p := 271) (m := 271) (b := 797459316379358192070877865519134425210720358128752020027700399477760901922916572954867716496398529147073090569001009024054930975318816331350108458072797950373755684041105569645471498518310480716962517507102167165274216313392138149481651669189919507248427240652974645831442509200060183838459557949326863356584627583608747276988213792606422406746448642616905342268227084236838365922927439081877507709062167747926361334664605443048305620064817480096897513980057941594251922983134076346845340107195598045891396541048509973648000233293513673265060040505754478258166291621199750401366368642372344839732783422020752565647664349688699606059878540934284060949306401) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_76729 : ∃ W, Candidate 76729 W := by
  have hq : Nat.Prime 361010830324909747292418772563176895306859205776173285198555956678700361010830324909747292418772563176895306859205776173285198555956679018961403292432823097149321692902643492644022438171344683963061654387151796921572347021394626226466223555297651441339515651394185930280534017 := by
    refine prime_of_literal_certificate 485045206322533483883824230249113872171149617282529144848703982019515920656166649581391596342523690802211262122936924982506829925932024914 457 5 361010830324909747292418772563176895306859205776173285198555956678700361010830324909747292418772563176895306859205776173285198555956679018961403292432823097149321692902643492644022438171344683963061654387151796921572347021394626226466223555297651441339515651394185930280534017 180505415162454873646209386281588447653429602888086642599277978339350180505415162454873646209386281588447653429602888086642599277978339509480701646216411548574660846451321746322011219085672341981530827193575898460786173510697313113233111777648825720669757825697092965140267008
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_277 : (277 ^ 276 : ℕ).divisors.card = 277 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 277)]
  have hb : (277 ^ 276 : ℕ) = 133173024084353843630882439333094141829838769938169339293276955779480520603281497531788743369400185070645408021626284414942604310683745619258387150434339094590456311216873727687855742244545199785911715128984212280443685180812415751367071724962815007099247907850997094975611994934214978457734610210521580691445911690598075360200672926359109855748796097749827834446774034505071872151311779886027272210797517294439301238693077710383104181085000917080249893409508561344292842225226400999122067258132936499676295623047512578501160333818752335583234046860838256719597643285842633887717057320634950332544082858732060424207758816924675882213059863859556875053020323051008046456782961 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (133173024084353843630882439333094141829838769938169339293276955779480520603281497531788743369400185070645408021626284414942604310683745619258387150434339094590456311216873727687855742244545199785911715128984212280443685180812415751367071724962815007099247907850997094975611994934214978457734610210521580691445911690598075360200672926359109855748796097749827834446774034505071872151311779886027272210797517294439301238693077710383104181085000917080249893409508561344292842225226400999122067258132936499676295623047512578501160333818752335583234046860838256719597643285842633887717057320634950332544082858732060424207758816924675882213059863859556875053020323051008046456782961 : ℕ).divisors.card = 277 := by
    rw [← hb, h_277]
  exact ⟨_, candidate_of_prime_power_window
    (n := 76729) (p := 277) (m := 277) (b := 133173024084353843630882439333094141829838769938169339293276955779480520603281497531788743369400185070645408021626284414942604310683745619258387150434339094590456311216873727687855742244545199785911715128984212280443685180812415751367071724962815007099247907850997094975611994934214978457734610210521580691445911690598075360200672926359109855748796097749827834446774034505071872151311779886027272210797517294439301238693077710383104181085000917080249893409508561344292842225226400999122067258132936499676295623047512578501160333818752335583234046860838256719597643285842633887717057320634950332544082858732060424207758816924675882213059863859556875053020323051008046456782961) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_78961 : ∃ W, Candidate 78961 W := by
  have hq : Nat.Prime 3558718861209964412811387900355871886120996441281138790035587188612099644128113879003558718861209964412811387900355871886120996441281138810884894771010219394697341091938901301570974814572310271619892933013876881110942300613349318869264301937688459102201546780052266409711693201409 := by
    refine prime_of_literal_certificate 37354738142610591368944426095141387508732329845212570374524856266516322848576001427392535639145646783866914926616305666190611624077838852144 464 13 3558718861209964412811387900355871886120996441281138790035587188612099644128113879003558718861209964412811387900355871886120996441281138810884894771010219394697341091938901301570974814572310271619892933013876881110942300613349318869264301937688459102201546780052266409711693201409 1779359430604982206405693950177935943060498220640569395017793594306049822064056939501779359430604982206405693950177935943060498220640569405442447385505109697348670545969450650785487407286155135809946466506938440555471150306674659434632150968844229551100773390026133204855846600704
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_281 : (281 ^ 280 : ℕ).divisors.card = 281 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 281)]
  have hb : (281 ^ 280 : ℕ) = 43427974427514877017953538101796168870513405789175238853144009737985524083507070839761435102298876695860682902661840134725807164392796772552790466293973529096172821696756595431591708124478633736170019058265605966179894312706680887691440878233063269491072450738494362687762027075233706009760120825423559569181707684038016905678368569476034051143469165992553176341026165367491262399376820684549602878076238028722152984529687126536022734265115354478245496521142854209800748705836269790752125049892484824908050606859917549805678063783466338274551422955027006635835430147898566649815001487370180411772935389205240582886237748836352478210620478524886518091045549720541784483989275579221102401 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (43427974427514877017953538101796168870513405789175238853144009737985524083507070839761435102298876695860682902661840134725807164392796772552790466293973529096172821696756595431591708124478633736170019058265605966179894312706680887691440878233063269491072450738494362687762027075233706009760120825423559569181707684038016905678368569476034051143469165992553176341026165367491262399376820684549602878076238028722152984529687126536022734265115354478245496521142854209800748705836269790752125049892484824908050606859917549805678063783466338274551422955027006635835430147898566649815001487370180411772935389205240582886237748836352478210620478524886518091045549720541784483989275579221102401 : ℕ).divisors.card = 281 := by
    rw [← hb, h_281]
  exact ⟨_, candidate_of_prime_power_window
    (n := 78961) (p := 281) (m := 281) (b := 43427974427514877017953538101796168870513405789175238853144009737985524083507070839761435102298876695860682902661840134725807164392796772552790466293973529096172821696756595431591708124478633736170019058265605966179894312706680887691440878233063269491072450738494362687762027075233706009760120825423559569181707684038016905678368569476034051143469165992553176341026165367491262399376820684549602878076238028722152984529687126536022734265115354478245496521142854209800748705836269790752125049892484824908050606859917549805678063783466338274551422955027006635835430147898566649815001487370180411772935389205240582886237748836352478210620478524886518091045549720541784483989275579221102401) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_80089 : ∃ W, Candidate 80089 W := by
  have hq : Nat.Prime 353356890459363957597173144876325088339222614840989399293286219081272084805653710247349823321554770318021201413427561837455830388692579505372438047567676874830987241700974207989597947361393609918066866389832460163804304563820986054362150549663601601386722516706782891524750051377153 := by
    refine prime_of_literal_certificate 463634338254133223262958645438813157683471055057629517457662747830878388712449487680976259478795350983507203815334889231429411058563282570367 467 5 353356890459363957597173144876325088339222614840989399293286219081272084805653710247349823321554770318021201413427561837455830388692579505372438047567676874830987241700974207989597947361393609918066866389832460163804304563820986054362150549663601601386722516706782891524750051377153 176678445229681978798586572438162544169611307420494699646643109540636042402826855123674911660777385159010600706713780918727915194346289752686219023783838437415493620850487103994798973680696804959033433194916230081902152281910493027181075274831800800693361258353391445762375025688576
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_283 : (283 ^ 282 : ℕ).divisors.card = 283 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 283)]
  have hb : (283 ^ 282 : ℕ) = 25338145043276512954392722301512727543543159797270131462187126266978388260428221488338086856925241867710197139821439541609979278437900564930562223150633457632620642301127539195808525882560607342288144125150381281151613974170660894212115010919160730123850522051190461762306494436500757532901134396133827127988721457612094995237424296273477917396462364713222686681474839261233680760738200862620343765572326437200619984741836522642398202378806992711424518261799158863403581935531047729003099120469988369401194155098320643532542538858797893233665940314041642541946859569666320104853775475479635054322912182056134779957275814342484703196531312208038539179933336786313709570659825612635935031085689 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (25338145043276512954392722301512727543543159797270131462187126266978388260428221488338086856925241867710197139821439541609979278437900564930562223150633457632620642301127539195808525882560607342288144125150381281151613974170660894212115010919160730123850522051190461762306494436500757532901134396133827127988721457612094995237424296273477917396462364713222686681474839261233680760738200862620343765572326437200619984741836522642398202378806992711424518261799158863403581935531047729003099120469988369401194155098320643532542538858797893233665940314041642541946859569666320104853775475479635054322912182056134779957275814342484703196531312208038539179933336786313709570659825612635935031085689 : ℕ).divisors.card = 283 := by
    rw [← hb, h_283]
  exact ⟨_, candidate_of_prime_power_window
    (n := 80089) (p := 283) (m := 283) (b := 25338145043276512954392722301512727543543159797270131462187126266978388260428221488338086856925241867710197139821439541609979278437900564930562223150633457632620642301127539195808525882560607342288144125150381281151613974170660894212115010919160730123850522051190461762306494436500757532901134396133827127988721457612094995237424296273477917396462364713222686681474839261233680760738200862620343765572326437200619984741836522642398202378806992711424518261799158863403581935531047729003099120469988369401194155098320643532542538858797893233665940314041642541946859569666320104853775475479635054322912182056134779957275814342484703196531312208038539179933336786313709570659825612635935031085689) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_85849 : ∃ W, Candidate 85849 W := by
  have hq : Nat.Prime 3412969283276450511945392491467576791808873720136518771331058020477815699658703071672354948805460750853242320819112627986348122866894197952218508977294490507712147438612054179593637280475158449306338399087192255620806988713023888324754165609313754421461426014801095588366973973287977921544193 := by
    refine prime_of_literal_certificate 34165240532134828061938314251475708118327354608557679222684621358132888743331754251868415658709707508369039250328864309810735638608290367617844081 484 3 3412969283276450511945392491467576791808873720136518771331058020477815699658703071672354948805460750853242320819112627986348122866894197952218508977294490507712147438612054179593637280475158449306338399087192255620806988713023888324754165609313754421461426014801095588366973973287977921544193 1706484641638225255972696245733788395904436860068259385665529010238907849829351535836177474402730375426621160409556313993174061433447098976109254488647245253856073719306027089796818640237579224653169199543596127810403494356511944162377082804656877210730713007400547794183486986643988960772096
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_293 : (293 ^ 292 : ℕ).divisors.card = 293 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 293)]
  have hb : (293 ^ 292 : ℕ) = 2115169343773023716198415106474195227902373872103831707119773763623682993877260192719447208534919860678713927818566954090325192085548025718094539379815343709223143654205046038543046859692285046097160737812776001418248148274898466255616659172132659471070602596799668491800216591669562308700840633132650569506092227884974939232741302830120565432089508328674295971887902747736195020388073321440601089482979411110657443397777692258178744959241387617416021157189829405236963206439537594981802884516050933354057378851985134905468372936657734076489802253601777407220098919222468903254548072125039014596212395003814227348923675255140410334161294187389598393226061052468602107002000634133727367610823408635373052167775804287628401 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (2115169343773023716198415106474195227902373872103831707119773763623682993877260192719447208534919860678713927818566954090325192085548025718094539379815343709223143654205046038543046859692285046097160737812776001418248148274898466255616659172132659471070602596799668491800216591669562308700840633132650569506092227884974939232741302830120565432089508328674295971887902747736195020388073321440601089482979411110657443397777692258178744959241387617416021157189829405236963206439537594981802884516050933354057378851985134905468372936657734076489802253601777407220098919222468903254548072125039014596212395003814227348923675255140410334161294187389598393226061052468602107002000634133727367610823408635373052167775804287628401 : ℕ).divisors.card = 293 := by
    rw [← hb, h_293]
  exact ⟨_, candidate_of_prime_power_window
    (n := 85849) (p := 293) (m := 293) (b := 2115169343773023716198415106474195227902373872103831707119773763623682993877260192719447208534919860678713927818566954090325192085548025718094539379815343709223143654205046038543046859692285046097160737812776001418248148274898466255616659172132659471070602596799668491800216591669562308700840633132650569506092227884974939232741302830120565432089508328674295971887902747736195020388073321440601089482979411110657443397777692258178744959241387617416021157189829405236963206439537594981802884516050933354057378851985134905468372936657734076489802253601777407220098919222468903254548072125039014596212395003814227348923675255140410334161294187389598393226061052468602107002000634133727367610823408635373052167775804287628401) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_94249 : ∃ W, Candidate 94249 W := by
  have hq : Nat.Prime 325732899022801302931596091205211726384364820846905537459283387622149837133550488599348534201954397394136807817589576547231270358306188925081433224755768006055281605524499811067033223931394349653774186521131230611758888628607851978192512973406934792720049085168960564107235260418540135911821424098226995201 := by
    refine prime_of_literal_certificate 388708311723789276523307638590902089244376366624125440743792486421174117788670660843579147382432719393433829485646181183239751301379820334096998818480450 507 7 325732899022801302931596091205211726384364820846905537459283387622149837133550488599348534201954397394136807817589576547231270358306188925081433224755768006055281605524499811067033223931394349653774186521131230611758888628607851978192512973406934792720049085168960564107235260418540135911821424098226995201 162866449511400651465798045602605863192182410423452768729641693811074918566775244299674267100977198697068403908794788273615635179153094462540716612377884003027640802762249905533516611965697174826887093260565615305879444314303925989096256486703467396360024542584480282053617630209270067955910712049113497600
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_307 : (307 ^ 306 : ℕ).divisors.card = 307 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 307)]
  have hb : (307 ^ 306 : ℕ) = 115969262692109809777370018675870845885452401453928173665674414061600060861034371402296396883691525680683829549732869946849707058822982329524094022501351596613037575466755493245742639635130809563715827069814939638879105386029957626902919544978211853283015701102586775884229004212314423866432904596903885520328050938369682479861558950960477041894034931162315504537867078601215149082279329731995132794800725178126229223990160303981366860383423934208073942029956784184898368541714959028022198192989136553692779997786521758651352035391798721383219462016349459374653463056371289649960970312995429092794603846735654929418852780048977688095030901542286963577184120154804730149534068266173463128339012960464946167224966633962643927782192933503575059091541877554763670249 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (115969262692109809777370018675870845885452401453928173665674414061600060861034371402296396883691525680683829549732869946849707058822982329524094022501351596613037575466755493245742639635130809563715827069814939638879105386029957626902919544978211853283015701102586775884229004212314423866432904596903885520328050938369682479861558950960477041894034931162315504537867078601215149082279329731995132794800725178126229223990160303981366860383423934208073942029956784184898368541714959028022198192989136553692779997786521758651352035391798721383219462016349459374653463056371289649960970312995429092794603846735654929418852780048977688095030901542286963577184120154804730149534068266173463128339012960464946167224966633962643927782192933503575059091541877554763670249 : ℕ).divisors.card = 307 := by
    rw [← hb, h_307]
  exact ⟨_, candidate_of_prime_power_window
    (n := 94249) (p := 307) (m := 307) (b := 115969262692109809777370018675870845885452401453928173665674414061600060861034371402296396883691525680683829549732869946849707058822982329524094022501351596613037575466755493245742639635130809563715827069814939638879105386029957626902919544978211853283015701102586775884229004212314423866432904596903885520328050938369682479861558950960477041894034931162315504537867078601215149082279329731995132794800725178126229223990160303981366860383423934208073942029956784184898368541714959028022198192989136553692779997786521758651352035391798721383219462016349459374653463056371289649960970312995429092794603846735654929418852780048977688095030901542286963577184120154804730149534068266173463128339012960464946167224966633962643927782192933503575059091541877554763670249) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_96721 : ∃ W, Candidate 96721 W := by
  have hq : Nat.Prime 3215434083601286173633440514469453376205787781350482315112540192926045016077170418006430868167202572347266881028938906752411575562700964630225080385852116832128651648552167301087738700525649082410260476820210132515624633417908307418677767014157382919989655257079990452985609618761484614970796533950896691740673 := by
    refine prime_of_literal_certificate 29977253742766104273677513325815650471770383981512889446428932207420733058963498010193628980709114965279387472893231919024970772086918419053400984041769079 514 3 3215434083601286173633440514469453376205787781350482315112540192926045016077170418006430868167202572347266881028938906752411575562700964630225080385852116832128651648552167301087738700525649082410260476820210132515624633417908307418677767014157382919989655257079990452985609618761484614970796533950896691740673 1607717041800643086816720257234726688102893890675241157556270096463022508038585209003215434083601286173633440514469453376205787781350482315112540192926058416064325824276083650543869350262824541205130238410105066257812316708954153709338883507078691459994827628539995226492804809380742307485398266975448345870336
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_311 : (311 ^ 310 : ℕ).divisors.card = 311 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 311)]
  have hb : (311 ^ 310 : ℕ) = 56979757726318420459927615506130355691473589306686572142542970610818303534546749591266410204098598495094141196615238886530066242474428480718751043467037689031307796279102169529727980545341906827975488837857332318078424203215263621311047594063268988334244413601211971227670793994391370083506164387441144286656093132393042098995533700650075268566449805849771785005537736145985590376810240922850458318476142291797587443846122227417827347077412133795563301176267022025685799170100426309804920141107208698098330552880459771398186420368067762385976870689620467142491276873087775508489991249197232271472640728021477702015173154439453299651021450770211656066216212503438964538398235592038344890697942316717696874574358623229825785173024310185248875088638158431646036433863643375601 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (56979757726318420459927615506130355691473589306686572142542970610818303534546749591266410204098598495094141196615238886530066242474428480718751043467037689031307796279102169529727980545341906827975488837857332318078424203215263621311047594063268988334244413601211971227670793994391370083506164387441144286656093132393042098995533700650075268566449805849771785005537736145985590376810240922850458318476142291797587443846122227417827347077412133795563301176267022025685799170100426309804920141107208698098330552880459771398186420368067762385976870689620467142491276873087775508489991249197232271472640728021477702015173154439453299651021450770211656066216212503438964538398235592038344890697942316717696874574358623229825785173024310185248875088638158431646036433863643375601 : ℕ).divisors.card = 311 := by
    rw [← hb, h_311]
  exact ⟨_, candidate_of_prime_power_window
    (n := 96721) (p := 311) (m := 311) (b := 56979757726318420459927615506130355691473589306686572142542970610818303534546749591266410204098598495094141196615238886530066242474428480718751043467037689031307796279102169529727980545341906827975488837857332318078424203215263621311047594063268988334244413601211971227670793994391370083506164387441144286656093132393042098995533700650075268566449805849771785005537736145985590376810240922850458318476142291797587443846122227417827347077412133795563301176267022025685799170100426309804920141107208698098330552880459771398186420368067762385976870689620467142491276873087775508489991249197232271472640728021477702015173154439453299651021450770211656066216212503438964538398235592038344890697942316717696874574358623229825785173024310185248875088638158431646036433863643375601) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_97969 : ∃ W, Candidate 97969 W := by
  have hq : Nat.Prime 319488817891373801916932907348242811501597444089456869009584664536741214057507987220447284345047923322683706070287539936102236421725239616613418530351437955861944016011293009783050021686160903872506868722156557912665537566408629503807234800514076303387660909025977000577715735666751191275075326703873146813939713 := by
    refine prime_of_literal_certificate 372321322444099777520515441067438789805135360153774305824257105291846964110928429759194034065516563666209644731221850112490651362581135316517879634065100373 517 5 319488817891373801916932907348242811501597444089456869009584664536741214057507987220447284345047923322683706070287539936102236421725239616613418530351437955861944016011293009783050021686160903872506868722156557912665537566408629503807234800514076303387660909025977000577715735666751191275075326703873146813939713 159744408945686900958466453674121405750798722044728434504792332268370607028753993610223642172523961661341853035143769968051118210862619808306709265175718977930972008005646504891525010843080451936253434361078278956332768783204314751903617400257038151693830454512988500288857867833375595637537663351936573406969856
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_313 : (313 ^ 312 : ℕ).divisors.card = 313 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 313)]
  have hb : (313 ^ 312 : ℕ) = 40722395217260805140222644869575090681649150787343057154003547108745897641051003594188741928912141288465754631620498626042823368847298261032621597852253184875784455341729801479604467578166069309842185743918895166311419973834733686736725184624190404718198885435744929660165535353033824653238947539279433225341573721830073167299152992313903254576416072757094168778300891923800805680747900153865807390843885569123467111077832198031161068097834837567045433434642223991213436835557270088049664601898817713008436971736002307497257164555017614062552828824534593245318782746986057528648848051229057147505450074151033287613915056857883814037094054262874009051227064355540716697950544482116097241190751777310606799339341199722351489802045677535982330507237513569914864876197179105539087681 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (40722395217260805140222644869575090681649150787343057154003547108745897641051003594188741928912141288465754631620498626042823368847298261032621597852253184875784455341729801479604467578166069309842185743918895166311419973834733686736725184624190404718198885435744929660165535353033824653238947539279433225341573721830073167299152992313903254576416072757094168778300891923800805680747900153865807390843885569123467111077832198031161068097834837567045433434642223991213436835557270088049664601898817713008436971736002307497257164555017614062552828824534593245318782746986057528648848051229057147505450074151033287613915056857883814037094054262874009051227064355540716697950544482116097241190751777310606799339341199722351489802045677535982330507237513569914864876197179105539087681 : ℕ).divisors.card = 313 := by
    rw [← hb, h_313]
  exact ⟨_, candidate_of_prime_power_window
    (n := 97969) (p := 313) (m := 313) (b := 40722395217260805140222644869575090681649150787343057154003547108745897641051003594188741928912141288465754631620498626042823368847298261032621597852253184875784455341729801479604467578166069309842185743918895166311419973834733686736725184624190404718198885435744929660165535353033824653238947539279433225341573721830073167299152992313903254576416072757094168778300891923800805680747900153865807390843885569123467111077832198031161068097834837567045433434642223991213436835557270088049664601898817713008436971736002307497257164555017614062552828824534593245318782746986057528648848051229057147505450074151033287613915056857883814037094054262874009051227064355540716697950544482116097241190751777310606799339341199722351489802045677535982330507237513569914864876197179105539087681) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_100489 : ∃ W, Candidate 100489 W := by
  have hq : Nat.Prime 3154574132492113564668769716088328075709779179810725552050473186119873817034700315457413249211356466876971608832807570977917981072555205047318611987381703487439863235862001183712485606095265753411831562277769197881392702932689413084101608891470299233912125572277334201861044074638674069857529307068065801063479902209 := by
    refine prime_of_literal_certificate 28720567311958603697732978374928120368939118623849407956179138889084212284779327315316377332045219939748525926871164995369078735333176102639515064437691325894 524 11 3154574132492113564668769716088328075709779179810725552050473186119873817034700315457413249211356466876971608832807570977917981072555205047318611987381703487439863235862001183712485606095265753411831562277769197881392702932689413084101608891470299233912125572277334201861044074638674069857529307068065801063479902209 1577287066246056782334384858044164037854889589905362776025236593059936908517350157728706624605678233438485804416403785488958990536277602523659305993690851743719931617931000591856242803047632876705915781138884598940696351466344706542050804445735149616956062786138667100930522037319337034928764653534032900531739951104
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_317 : (317 ^ 316 : ℕ).divisors.card = 317 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 317)]
  have hb : (317 ^ 316 : ℕ) = 21613587609628095203679889616478240440914535275897615244349893342673106250805138165316577098378043592961992163576230859325915659365358262341215122810222034033138517707916096091292768475422420747296829365564096633763296197127405711641933509642029908859201086558059390598399456361919602778909972424324786342502799223138880549695223432967443411008557734621767553536885620168565057443210395059691551622418195555196186523406287767822748620039557874955088662266814239621652687734917968171166532151313146067767177968589322651881142935112872265041919471101957007930858827181055479320173948632758690412408837168998628755381784091410003610462291915576987538982504755629255331297985999351052204893809764259314085577770504847767810111767135990253238433002849891655558965332296961304171377881241599688881 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (21613587609628095203679889616478240440914535275897615244349893342673106250805138165316577098378043592961992163576230859325915659365358262341215122810222034033138517707916096091292768475422420747296829365564096633763296197127405711641933509642029908859201086558059390598399456361919602778909972424324786342502799223138880549695223432967443411008557734621767553536885620168565057443210395059691551622418195555196186523406287767822748620039557874955088662266814239621652687734917968171166532151313146067767177968589322651881142935112872265041919471101957007930858827181055479320173948632758690412408837168998628755381784091410003610462291915576987538982504755629255331297985999351052204893809764259314085577770504847767810111767135990253238433002849891655558965332296961304171377881241599688881 : ℕ).divisors.card = 317 := by
    rw [← hb, h_317]
  exact ⟨_, candidate_of_prime_power_window
    (n := 100489) (p := 317) (m := 317) (b := 21613587609628095203679889616478240440914535275897615244349893342673106250805138165316577098378043592961992163576230859325915659365358262341215122810222034033138517707916096091292768475422420747296829365564096633763296197127405711641933509642029908859201086558059390598399456361919602778909972424324786342502799223138880549695223432967443411008557734621767553536885620168565057443210395059691551622418195555196186523406287767822748620039557874955088662266814239621652687734917968171166532151313146067767177968589322651881142935112872265041919471101957007930858827181055479320173948632758690412408837168998628755381784091410003610462291915576987538982504755629255331297985999351052204893809764259314085577770504847767810111767135990253238433002849891655558965332296961304171377881241599688881) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_109561 : ∃ W, Candidate 109561 W := by
  have hq : Nat.Prime 302114803625377643504531722054380664652567975830815709969788519637462235649546827794561933534743202416918429003021148036253776435045317220543806646525679758308157120951600817713908139540503895118663937356683017925962572937836353818111919128490115814282755724370703325915504468470461085564963873144511528938105143808380641258504193 := by
    refine prime_of_literal_certificate 327894689017223712979535471091177317921621943663983990494534581371653666823113676246750088770163913540259686799141550479410564759008719645120091864232503764872674732 547 5 302114803625377643504531722054380664652567975830815709969788519637462235649546827794561933534743202416918429003021148036253776435045317220543806646525679758308157120951600817713908139540503895118663937356683017925962572937836353818111919128490115814282755724370703325915504468470461085564963873144511528938105143808380641258504193 151057401812688821752265861027190332326283987915407854984894259818731117824773413897280966767371601208459214501510574018126888217522658610271903323262839879154078560475800408856954069770251947559331968678341508962981286468918176909055959564245057907141377862185351662957752234235230542782481936572255764469052571904190320629252096
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_331 : (331 ^ 330 : ℕ).divisors.card = 331 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 331)]
  have hb : (331 ^ 330 : ℕ) = 3493316586871472623274179923987134256041641168410571808711001121905120377937354186369237994347873899089302955190000171400258964594894860607254212711301592796181524062403198301011136700801709059246046706770237277058761977218141154349006810676674692573231143738519895370175054042834407235775941070065916628248805922513518856602733400564417043741584494018413120010330744213380317961930261968202073481197162110678501093888040937938915041717228788652623579302759984520682185225270577200322775972470610666376386690411497826593281493884101374018205171434800985324722904591139294325531999478604078281597685556905696370048449857463825777256309229285939274956840524442299868114458398228156429390782059499063730079126609352240180762703614891173102433619676355268459295780310374947342158383227082235569601775247392308533606807644368441854765401 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (3493316586871472623274179923987134256041641168410571808711001121905120377937354186369237994347873899089302955190000171400258964594894860607254212711301592796181524062403198301011136700801709059246046706770237277058761977218141154349006810676674692573231143738519895370175054042834407235775941070065916628248805922513518856602733400564417043741584494018413120010330744213380317961930261968202073481197162110678501093888040937938915041717228788652623579302759984520682185225270577200322775972470610666376386690411497826593281493884101374018205171434800985324722904591139294325531999478604078281597685556905696370048449857463825777256309229285939274956840524442299868114458398228156429390782059499063730079126609352240180762703614891173102433619676355268459295780310374947342158383227082235569601775247392308533606807644368441854765401 : ℕ).divisors.card = 331 := by
    rw [← hb, h_331]
  exact ⟨_, candidate_of_prime_power_window
    (n := 109561) (p := 331) (m := 331) (b := 3493316586871472623274179923987134256041641168410571808711001121905120377937354186369237994347873899089302955190000171400258964594894860607254212711301592796181524062403198301011136700801709059246046706770237277058761977218141154349006810676674692573231143738519895370175054042834407235775941070065916628248805922513518856602733400564417043741584494018413120010330744213380317961930261968202073481197162110678501093888040937938915041717228788652623579302759984520682185225270577200322775972470610666376386690411497826593281493884101374018205171434800985324722904591139294325531999478604078281597685556905696370048449857463825777256309229285939274956840524442299868114458398228156429390782059499063730079126609352240180762703614891173102433619676355268459295780310374947342158383227082235569601775247392308533606807644368441854765401) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_113569 : ∃ W, Candidate 113569 W := by
  have hq : Nat.Prime 296735905044510385756676557863501483679525222551928783382789317507418397626112759643916913946587537091988130563798219584569732937685459940652818991097922848664688427376636838011740528295667376194377960606960406119684433824720279083827391588040162488366888969703003384332552148921403049800727214856446780663193284113646000667141850791937 := by
    refine prime_of_literal_certificate 314508595096616077627232013084139964971418488480557715289117403195756919158158576472303526587201685894108042964449222252541082086980382402560362594645304230146673685219 557 3 296735905044510385756676557863501483679525222551928783382789317507418397626112759643916913946587537091988130563798219584569732937685459940652818991097922848664688427376636838011740528295667376194377960606960406119684433824720279083827391588040162488366888969703003384332552148921403049800727214856446780663193284113646000667141850791937 148367952522255192878338278931750741839762611275964391691394658753709198813056379821958456973293768545994065281899109792284866468842729970326409495548961424332344213688318419005870264147833688097188980303480203059842216912360139541913695794020081244183444484851501692166276074460701524900363607428223390331596642056823000333570925395968
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_337 : (337 ^ 336 : ℕ).divisors.card = 337 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 337)]
  have hb : (337 ^ 336 : ℕ) = 1921527891593472563087253988526625396288979220414853523745077742817016120804844277094787825508845285250994326700551333021688727459480782693109671127282466795618562517622117422887172632770228167384865062704381124894125597822175789674237492936301730293297820398618912957231233685210761686301550348364470996327287710096545543536201767161169376644628747927115210479985333629329634736886116478206801403861737648328607416310834365558642913664446058690879676652158638382482418046849066919564532349641093950463158976058342811646825615826527842252054970601746139709272657204702085071998148838760317259265343762492637112557553935682746869453167578456862794432301635260583428009265438356771691547105078663598263720841054748590735999006602754061915835394542249175071140833665762245829188647833647457375657790173377136853640441352761318458666689865520017581789441 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (1921527891593472563087253988526625396288979220414853523745077742817016120804844277094787825508845285250994326700551333021688727459480782693109671127282466795618562517622117422887172632770228167384865062704381124894125597822175789674237492936301730293297820398618912957231233685210761686301550348364470996327287710096545543536201767161169376644628747927115210479985333629329634736886116478206801403861737648328607416310834365558642913664446058690879676652158638382482418046849066919564532349641093950463158976058342811646825615826527842252054970601746139709272657204702085071998148838760317259265343762492637112557553935682746869453167578456862794432301635260583428009265438356771691547105078663598263720841054748590735999006602754061915835394542249175071140833665762245829188647833647457375657790173377136853640441352761318458666689865520017581789441 : ℕ).divisors.card = 337 := by
    rw [← hb, h_337]
  exact ⟨_, candidate_of_prime_power_window
    (n := 113569) (p := 337) (m := 337) (b := 1921527891593472563087253988526625396288979220414853523745077742817016120804844277094787825508845285250994326700551333021688727459480782693109671127282466795618562517622117422887172632770228167384865062704381124894125597822175789674237492936301730293297820398618912957231233685210761686301550348364470996327287710096545543536201767161169376644628747927115210479985333629329634736886116478206801403861737648328607416310834365558642913664446058690879676652158638382482418046849066919564532349641093950463158976058342811646825615826527842252054970601746139709272657204702085071998148838760317259265343762492637112557553935682746869453167578456862794432301635260583428009265438356771691547105078663598263720841054748590735999006602754061915835394542249175071140833665762245829188647833647457375657790173377136853640441352761318458666689865520017581789441) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_120409 : ∃ W, Candidate 120409 W := by
  have hq : Nat.Prime 2881844380403458213256484149855907780979827089337175792507204610951008645533141210374639769452449567723342939481268011527377521613832853025936599423631123919308357348703176569411490281730505397915513608898116713806415006509219451523715318988206425811076881508810318841113543050537705772830087981112663245564604794621230176430833295151767536795649 := by
    refine prime_of_literal_certificate 46607200137777462900640916811964565220095952990066550330096666353415929153969818146528651195113638027010611709031597170038292376740816262396487450677379212639197547710901872 573 7 2881844380403458213256484149855907780979827089337175792507204610951008645533141210374639769452449567723342939481268011527377521613832853025936599423631123919308357348703176569411490281730505397915513608898116713806415006509219451523715318988206425811076881508810318841113543050537705772830087981112663245564604794621230176430833295151767536795649 1440922190201729106628242074927953890489913544668587896253602305475504322766570605187319884726224783861671469740634005763688760806916426512968299711815561959654178674351588284705745140865252698957756804449058356903207503254609725761857659494103212905538440754405159420556771525268852886415043990556331622782302397310615088215416647575883768397824
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_347 : (347 ^ 346 : ℕ).divisors.card = 347 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 347)]
  have hb : (347 ^ 346 : ℕ) = 899494014242003186660844013187595730508530968736722211570191349548075092072662138864286033751966158984706104188936711011152994780658821363410733022559682141497226634303918682745651621785307789401287333174278569348081415132748321199128515701308164571864273806195174432320976888380200052013120082639245736661777229292993420286653388751614218720531679689635559776858404317151348347653755414945335165919496880275048675951281658775077518839743121085183418355481302374543412652090814777628442873066689349971691251120780569961064294472879849531716317560744443287264909074865943095517928810596734187911105863414055062113160929514389152006041357696097780687022904961919235435128468306075578743302652605880641663009829927406637065099844362502633486241765528956707952813680574405494955828921871438407181600086157584321727205320131781703085752276899610059847024198235457363709834044927355129 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (899494014242003186660844013187595730508530968736722211570191349548075092072662138864286033751966158984706104188936711011152994780658821363410733022559682141497226634303918682745651621785307789401287333174278569348081415132748321199128515701308164571864273806195174432320976888380200052013120082639245736661777229292993420286653388751614218720531679689635559776858404317151348347653755414945335165919496880275048675951281658775077518839743121085183418355481302374543412652090814777628442873066689349971691251120780569961064294472879849531716317560744443287264909074865943095517928810596734187911105863414055062113160929514389152006041357696097780687022904961919235435128468306075578743302652605880641663009829927406637065099844362502633486241765528956707952813680574405494955828921871438407181600086157584321727205320131781703085752276899610059847024198235457363709834044927355129 : ℕ).divisors.card = 347 := by
    rw [← hb, h_347]
  exact ⟨_, candidate_of_prime_power_window
    (n := 120409) (p := 347) (m := 347) (b := 899494014242003186660844013187595730508530968736722211570191349548075092072662138864286033751966158984706104188936711011152994780658821363410733022559682141497226634303918682745651621785307789401287333174278569348081415132748321199128515701308164571864273806195174432320976888380200052013120082639245736661777229292993420286653388751614218720531679689635559776858404317151348347653755414945335165919496880275048675951281658775077518839743121085183418355481302374543412652090814777628442873066689349971691251120780569961064294472879849531716317560744443287264909074865943095517928810596734187911105863414055062113160929514389152006041357696097780687022904961919235435128468306075578743302652605880641663009829927406637065099844362502633486241765528956707952813680574405494955828921871438407181600086157584321727205320131781703085752276899610059847024198235457363709834044927355129) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_121801 : ∃ W, Candidate 121801 W := by
  have hq : Nat.Prime 286532951289398280802292263610315186246418338108882521489971346704871060171919770773638968481375358166189111747851002865329512893982808022922636103151862464183381088825214914582462954481151469598744541318259056127473256235161124193139111061341194136483111145599065037501042782585612922904966031130225425226377841126537600857986007393899349144502273 := by
    refine prime_of_literal_certificate 289625688535257514801618877753433096908547558874518140482513309896764459463243676519438430600007743470141158005622568373984374189274055212241782689560361511207047798275123813 577 5 286532951289398280802292263610315186246418338108882521489971346704871060171919770773638968481375358166189111747851002865329512893982808022922636103151862464183381088825214914582462954481151469598744541318259056127473256235161124193139111061341194136483111145599065037501042782585612922904966031130225425226377841126537600857986007393899349144502273 143266475644699140401146131805157593123209169054441260744985673352435530085959885386819484240687679083094555873925501432664756446991404011461318051575931232091690544412607457291231477240575734799372270659129528063736628117580562096569555530670597068241555572799532518750521391292806461452483015565112712613188920563268800428993003696949674572251136
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_349 : (349 ^ 348 : ℕ).divisors.card = 349 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 349)]
  have hb : (349 ^ 348 : ℕ) = 800292195771236435718585863861660269767484183321458137660902886453565800491524180044166739155151054429563652850749414417709323935980132441716016455539886934726164825489374713597760973292657545547011384830490866060377447836735642276583597716160013830381379722704570544140927067427762145478483362293312782372023133760175652667088822782864948192463561227465841034409891118941692951982756889777520041911463797540187946371099775375537066340751999778197577576147236473565292117187566806536179236023603244700491332742057433133256358826876837377494708502751391713469851414190485521092028526191635882277510622380039325691262370862364169187303557211362134476858337116329676784690414318820486367840510310523429927859198915246058693311499079350161512185675722914371087520263432809265178482304614618026265042981040715686389565680779697858972691704689387641431207380597660558585372434499629186433201 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (800292195771236435718585863861660269767484183321458137660902886453565800491524180044166739155151054429563652850749414417709323935980132441716016455539886934726164825489374713597760973292657545547011384830490866060377447836735642276583597716160013830381379722704570544140927067427762145478483362293312782372023133760175652667088822782864948192463561227465841034409891118941692951982756889777520041911463797540187946371099775375537066340751999778197577576147236473565292117187566806536179236023603244700491332742057433133256358826876837377494708502751391713469851414190485521092028526191635882277510622380039325691262370862364169187303557211362134476858337116329676784690414318820486367840510310523429927859198915246058693311499079350161512185675722914371087520263432809265178482304614618026265042981040715686389565680779697858972691704689387641431207380597660558585372434499629186433201 : ℕ).divisors.card = 349 := by
    rw [← hb, h_349]
  exact ⟨_, candidate_of_prime_power_window
    (n := 121801) (p := 349) (m := 349) (b := 800292195771236435718585863861660269767484183321458137660902886453565800491524180044166739155151054429563652850749414417709323935980132441716016455539886934726164825489374713597760973292657545547011384830490866060377447836735642276583597716160013830381379722704570544140927067427762145478483362293312782372023133760175652667088822782864948192463561227465841034409891118941692951982756889777520041911463797540187946371099775375537066340751999778197577576147236473565292117187566806536179236023603244700491332742057433133256358826876837377494708502751391713469851414190485521092028526191635882277510622380039325691262370862364169187303557211362134476858337116329676784690414318820486367840510310523429927859198915246058693311499079350161512185675722914371087520263432809265178482304614618026265042981040715686389565680779697858972691704689387641431207380597660558585372434499629186433201) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_124609 : ∃ W, Candidate 124609 W := by
  have hq : Nat.Prime 2832861189801699716713881019830028328611898016997167138810198300283286118980169971671388101983002832861189801699716713881019830028328611898016997167138810198300283286118980191513021419425755020230937410529002345911213433738134428910938866142760797817535878457946985455325019176931947105116615503729767173583458720512144628748875276201380142046586601473 := by
    refine prime_of_literal_certificate 44741220475745782872594275998560619166555903880668746028858509717586223598031180552976280222823434167439475984402565670379137124670965505078072839348692531609091572945298426992 583 3 2832861189801699716713881019830028328611898016997167138810198300283286118980169971671388101983002832861189801699716713881019830028328611898016997167138810198300283286118980191513021419425755020230937410529002345911213433738134428910938866142760797817535878457946985455325019176931947105116615503729767173583458720512144628748875276201380142046586601473 1416430594900849858356940509915014164305949008498583569405099150141643059490084985835694050991501416430594900849858356940509915014164305949008498583569405099150141643059490095756510709712877510115468705264501172955606716869067214455469433071380398908767939228973492727662509588465973552558307751864883586791729360256072314374437638100690071023293300736
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_353 : (353 ^ 352 : ℕ).divisors.card = 353 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 353)]
  have hb : (353 ^ 352 : ℕ) = 655686582268889379373819226752170005160116857248767461201699979493940078145479132803773358843391756851633370162329865415605623454970462971283938918319068834843951602246614509079038931812985846385284612069251935507885120867066903348003302048424562084867924294976616371612775973995993598299950756702056494949265886402915684145820762188812895647382215214302322009203767006534776295018788885149054530306589996011690861283849684526820435911792880402884488990491354413967945402209745902381379623918704552375817387256843226814153599732818685828099709666678971083009388037105866219594373645449873520725074492010017491580690531785882055409054592874974475964437997385999583069662365022915297185277946593138719265099839193596780311188506485298740536588055435185231354584300702028407267866171500579751900573083575207157672269026452070601867788384212201949399709063366612465362938898288247473604123013684208641 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (655686582268889379373819226752170005160116857248767461201699979493940078145479132803773358843391756851633370162329865415605623454970462971283938918319068834843951602246614509079038931812985846385284612069251935507885120867066903348003302048424562084867924294976616371612775973995993598299950756702056494949265886402915684145820762188812895647382215214302322009203767006534776295018788885149054530306589996011690861283849684526820435911792880402884488990491354413967945402209745902381379623918704552375817387256843226814153599732818685828099709666678971083009388037105866219594373645449873520725074492010017491580690531785882055409054592874974475964437997385999583069662365022915297185277946593138719265099839193596780311188506485298740536588055435185231354584300702028407267866171500579751900573083575207157672269026452070601867788384212201949399709063366612465362938898288247473604123013684208641 : ℕ).divisors.card = 353 := by
    rw [← hb, h_353]
  exact ⟨_, candidate_of_prime_power_window
    (n := 124609) (p := 353) (m := 353) (b := 655686582268889379373819226752170005160116857248767461201699979493940078145479132803773358843391756851633370162329865415605623454970462971283938918319068834843951602246614509079038931812985846385284612069251935507885120867066903348003302048424562084867924294976616371612775973995993598299950756702056494949265886402915684145820762188812895647382215214302322009203767006534776295018788885149054530306589996011690861283849684526820435911792880402884488990491354413967945402209745902381379623918704552375817387256843226814153599732818685828099709666678971083009388037105866219594373645449873520725074492010017491580690531785882055409054592874974475964437997385999583069662365022915297185277946593138719265099839193596780311188506485298740536588055435185231354584300702028407267866171500579751900573083575207157672269026452070601867788384212201949399709063366612465362938898288247473604123013684208641) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_128881 : ∃ W, Candidate 128881 W := by
  have hq : Nat.Prime 2785515320334261838440111420612813370473537604456824512534818941504178272980501392757660167130919220055710306406685236768802228412256267409470752089136490250696378830083565459649322462807691539542800637998960915258466086120201649060119328807642986474749125003940126640301187207271824902766005811522757269628096251569350118199242367766618071279761466473840641 := by
    refine prime_of_literal_certificate 42962359712140552516826741565905451791527664927195952701152980094195946123414124344970368315461438732552813322853482116240412291654473209252480066945096142871935185763651050575335 593 3 2785515320334261838440111420612813370473537604456824512534818941504178272980501392757660167130919220055710306406685236768802228412256267409470752089136490250696378830083565459649322462807691539542800637998960915258466086120201649060119328807642986474749125003940126640301187207271824902766005811522757269628096251569350118199242367766618071279761466473840641 1392757660167130919220055710306406685236768802228412256267409470752089136490250696378830083565459610027855153203342618384401114206128133704735376044568245125348189415041782729824661231403845769771400318999480457629233043060100824530059664403821493237374562501970063320150593603635912451383002905761378634814048125784675059099621183883309035639880733236920320
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_359 : (359 ^ 358 : ℕ).divisors.card = 359 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 359)]
  have hb : (359 ^ 358 : ℕ) = 529434930139061759490522179527392881668018384815530731817352415462851487060436848095274623199019250456074906733247832417646580134380487852130398329829581285971296876209694574298723513718271179570317944904108915304440983176663617088171442642797997697021612320609629499676956874499903274691565356177675551729295967706859533788603855271977808059166194163841151314937932023941143475018212758290132408209306947865262777206259996440032159869428492627719635498879252864706614436873141379719134484930227738811807956219446924042416476650688374309209668441668134560669832023091859127304521957999925701417771995683595883222224307472385516093621926225440018239911911998751394445047118656140753939466128333022446094121720899851475133457425620443837928354830208214693736936175768613089409583794634679056896419982969530635690436146959281149529494797408560806329531658109600251155349745151687071891604280043409003115322394500963921 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (529434930139061759490522179527392881668018384815530731817352415462851487060436848095274623199019250456074906733247832417646580134380487852130398329829581285971296876209694574298723513718271179570317944904108915304440983176663617088171442642797997697021612320609629499676956874499903274691565356177675551729295967706859533788603855271977808059166194163841151314937932023941143475018212758290132408209306947865262777206259996440032159869428492627719635498879252864706614436873141379719134484930227738811807956219446924042416476650688374309209668441668134560669832023091859127304521957999925701417771995683595883222224307472385516093621926225440018239911911998751394445047118656140753939466128333022446094121720899851475133457425620443837928354830208214693736936175768613089409583794634679056896419982969530635690436146959281149529494797408560806329531658109600251155349745151687071891604280043409003115322394500963921 : ℕ).divisors.card = 359 := by
    rw [← hb, h_359]
  exact ⟨_, candidate_of_prime_power_window
    (n := 128881) (p := 359) (m := 359) (b := 529434930139061759490522179527392881668018384815530731817352415462851487060436848095274623199019250456074906733247832417646580134380487852130398329829581285971296876209694574298723513718271179570317944904108915304440983176663617088171442642797997697021612320609629499676956874499903274691565356177675551729295967706859533788603855271977808059166194163841151314937932023941143475018212758290132408209306947865262777206259996440032159869428492627719635498879252864706614436873141379719134484930227738811807956219446924042416476650688374309209668441668134560669832023091859127304521957999925701417771995683595883222224307472385516093621926225440018239911911998751394445047118656140753939466128333022446094121720899851475133457425620443837928354830208214693736936175768613089409583794634679056896419982969530635690436146959281149529494797408560806329531658109600251155349745151687071891604280043409003115322394500963921) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_134689 : ∃ W, Candidate 134689 W := by
  have hq : Nat.Prime 272479564032697547683923705722070844686648501362397820163487738419618528610354223433242506811989100817438692098092643051771117166212534059945504087193460490463215258855585831062670342549627096313502898510585667155547521372409910915386934544354434660494634240645779639806639980912792044993106114439795486775129417101221949039253749470196713044671524562710414604894209 := by
    refine prime_of_literal_certificate 513010870466383710350125603438459838307008888477072967436627209034145915544163197691519413678349599562358304736208385656050031289380344554986866432902223851375726823575826191709852236 606 11 272479564032697547683923705722070844686648501362397820163487738419618528610354223433242506811989100817438692098092643051771117166212534059945504087193460490463215258855585831062670342549627096313502898510585667155547521372409910915386934544354434660494634240645779639806639980912792044993106114439795486775129417101221949039253749470196713044671524562710414604894209 136239782016348773841961852861035422343324250681198910081743869209809264305177111716621253405994550408719346049046321525885558583106267029972752043596730245231607629427792915531335171274813548156751449255292833577773760686204955457693467272177217330247317120322889819903319990456396022496553057219897743387564708550610974519626874735098356522335762281355207302447104
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_367 : (367 ^ 366 : ℕ).divisors.card = 367 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 367)]
  have hb : (367 ^ 366 : ℕ) = 465349783572391766782147248805998415418074458303385064430725897035213441205624324544787830460017727332922075334382848562492814523261535959001364594550128030492726406498062509924081031207476729108267824019671157486786487827773225965482920541214699154062471045061699859308203109729671067041020662860473616947614679320444183880667102422457378461876565848966858690369753606728443744164283756791863850718313722644072155440782241638962980323337168192637430179676888226706421441493638958029331334212739555313914813144305253391050082315303515497159401469699093957499152790599261153284175736286448281731958054859312753209349528523181686201706820774810629835358794143062268228312791004849304505391261496667410823417853630576515878388969484034899589705602563997726070736925746087802215169715271331392766765274788655671952664136243455262030263780182548702925841340148121852114496275837231461387891848877056654991334003552010458173312520796066734623969 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (465349783572391766782147248805998415418074458303385064430725897035213441205624324544787830460017727332922075334382848562492814523261535959001364594550128030492726406498062509924081031207476729108267824019671157486786487827773225965482920541214699154062471045061699859308203109729671067041020662860473616947614679320444183880667102422457378461876565848966858690369753606728443744164283756791863850718313722644072155440782241638962980323337168192637430179676888226706421441493638958029331334212739555313914813144305253391050082315303515497159401469699093957499152790599261153284175736286448281731958054859312753209349528523181686201706820774810629835358794143062268228312791004849304505391261496667410823417853630576515878388969484034899589705602563997726070736925746087802215169715271331392766765274788655671952664136243455262030263780182548702925841340148121852114496275837231461387891848877056654991334003552010458173312520796066734623969 : ℕ).divisors.card = 367 := by
    rw [← hb, h_367]
  exact ⟨_, candidate_of_prime_power_window
    (n := 134689) (p := 367) (m := 367) (b := 465349783572391766782147248805998415418074458303385064430725897035213441205624324544787830460017727332922075334382848562492814523261535959001364594550128030492726406498062509924081031207476729108267824019671157486786487827773225965482920541214699154062471045061699859308203109729671067041020662860473616947614679320444183880667102422457378461876565848966858690369753606728443744164283756791863850718313722644072155440782241638962980323337168192637430179676888226706421441493638958029331334212739555313914813144305253391050082315303515497159401469699093957499152790599261153284175736286448281731958054859312753209349528523181686201706820774810629835358794143062268228312791004849304505391261496667410823417853630576515878388969484034899589705602563997726070736925746087802215169715271331392766765274788655671952664136243455262030263780182548702925841340148121852114496275837231461387891848877056654991334003552010458173312520796066734623969) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_139129 : ∃ W, Candidate 139129 W := by
  have hq : Nat.Prime 268096514745308310991957104557640750670241286863270777479892761394101876675603217158176943699731903485254691689008042895442359249329758713136729222520107238605898123324396782841823056505003028147252259213110471522585462207029859909326774140268942909631791852222905571024861873904490155241842775315938212042421009294148542326336080766945107143606458653083372145794577596417 := by
    refine prime_of_literal_certificate 492928403205541067198224113139647810873283192838591705369371506669768847930388880154541996952377008208846917513688834030900116986434385607825538237462079406456548844494408230242322965103 616 3 268096514745308310991957104557640750670241286863270777479892761394101876675603217158176943699731903485254691689008042895442359249329758713136729222520107238605898123324396782841823056505003028147252259213110471522585462207029859909326774140268942909631791852222905571024861873904490155241842775315938212042421009294148542326336080766945107143606458653083372145794577596417 134048257372654155495978552278820375335120643431635388739946380697050938337801608579088471849865951742627345844504021447721179624664879356568364611260053619302949061662198391420911528252501514073626129606555235761292731103514929954663387070134471454815895926111452785512430936952245077620921387657969106021210504647074271163168040383472553571803229326541686072897288798208
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_373 : (373 ^ 372 : ℕ).divisors.card = 373 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 373)]
  have hb : (373 ^ 372 : ℕ) = 473898607781589843904293982493606259198650446538049460545539881592982508834797276587145649058965377003117338110492504042982433281819121757415050524027706008782126122266731860755568976013410837298920800084260453304839169088913503723389546352995200222875863856274594825829027284642552040349428979926637561982041337979507055846382367049664464545366656828759026446042300779278568064665577691363708853657596652672285595514547695752257243013642316294508686787650769976437819537791142939766637320813592498267890237738038596020746448247845221494869264956286989413538552695108334240179693592964621143066594796235040103674788748692870048880357497036790193268576154667112937080132814784676085340325794774661676868256454231328132371995927002113762987043308053495085182465111502643236611893663273843003769321701904895410679015335245535918676766293551888923214868003179259143555992776368351188711645709753710707952284894981449642672469188512945350871794368807682223006321 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (473898607781589843904293982493606259198650446538049460545539881592982508834797276587145649058965377003117338110492504042982433281819121757415050524027706008782126122266731860755568976013410837298920800084260453304839169088913503723389546352995200222875863856274594825829027284642552040349428979926637561982041337979507055846382367049664464545366656828759026446042300779278568064665577691363708853657596652672285595514547695752257243013642316294508686787650769976437819537791142939766637320813592498267890237738038596020746448247845221494869264956286989413538552695108334240179693592964621143066594796235040103674788748692870048880357497036790193268576154667112937080132814784676085340325794774661676868256454231328132371995927002113762987043308053495085182465111502643236611893663273843003769321701904895410679015335245535918676766293551888923214868003179259143555992776368351188711645709753710707952284894981449642672469188512945350871794368807682223006321 : ℕ).divisors.card = 373 := by
    rw [← hb, h_373]
  exact ⟨_, candidate_of_prime_power_window
    (n := 139129) (p := 373) (m := 373) (b := 473898607781589843904293982493606259198650446538049460545539881592982508834797276587145649058965377003117338110492504042982433281819121757415050524027706008782126122266731860755568976013410837298920800084260453304839169088913503723389546352995200222875863856274594825829027284642552040349428979926637561982041337979507055846382367049664464545366656828759026446042300779278568064665577691363708853657596652672285595514547695752257243013642316294508686787650769976437819537791142939766637320813592498267890237738038596020746448247845221494869264956286989413538552695108334240179693592964621143066594796235040103674788748692870048880357497036790193268576154667112937080132814784676085340325794774661676868256454231328132371995927002113762987043308053495085182465111502643236611893663273843003769321701904895410679015335245535918676766293551888923214868003179259143555992776368351188711645709753710707952284894981449642672469188512945350871794368807682223006321) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_143641 : ∃ W, Candidate 143641 W := by
  have hq : Nat.Prime 263852242744063324538258575197889182058047493403693931398416886543535620052770448548812664907651715039577836411609498680738786279683377308707124010554089709762532981530343007915567282322024487464338272021854593093043199444484628321457557916010019874774406317125715227925446212102034752347674639312893809183013712562943659010791091397433505617205306453097416402334420268404965377 := by
    refine prime_of_literal_certificate 473754675120760889225700842577838043823524671547232401526363507966646861286988405697673165565315344816488446757003254590425419576445069858279718839084545108963485114498511373166398174274142 626 5 263852242744063324538258575197889182058047493403693931398416886543535620052770448548812664907651715039577836411609498680738786279683377308707124010554089709762532981530343007915567282322024487464338272021854593093043199444484628321457557916010019874774406317125715227925446212102034752347674639312893809183013712562943659010791091397433505617205306453097416402334420268404965377 131926121372031662269129287598944591029023746701846965699208443271767810026385224274406332453825857519788918205804749340369393139841688654353562005277044854881266490765171503957783641161012243732169136010927296546521599722242314160728778958005009937387203158562857613962723106051017376173837319656446904591506856281471829505395545698716752808602653226548708201167210134202482688
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_379 : (379 ^ 378 : ℕ).divisors.card = 379 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 379)]
  have hb : (379 ^ 378 : ℕ) = 531644552129370769941499685760173677145090657701836584188326291695974538771122479812251513580569364796940032500475839356326121059324925802169016205005289023550718211230965826178405596476544887149875912651100331557151071447337973046958456100061130136001453451963294459197717569364606565070105436060517435506381415770115479671995644456572903705322607299694313400246148007034543005047732764396768925287617264535458017328952394046853720202699161676908375277317077231985327746629434591211050732435340643947840946137619863410776417600510336481479066827120483655037262751329483969123295311484042563939482712272631297561031800445926141904787523680233929987909083624754857852491218745188794320118543467988222377999719377957043706229877844601695936095058033632579242315251652894134654019079071529693942161808104512052052335539592917359981867031509875015144765795590349742614922611978226734036590599003771126394892769877053208572856183769035090935386405403749957929921023080666976917561 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (531644552129370769941499685760173677145090657701836584188326291695974538771122479812251513580569364796940032500475839356326121059324925802169016205005289023550718211230965826178405596476544887149875912651100331557151071447337973046958456100061130136001453451963294459197717569364606565070105436060517435506381415770115479671995644456572903705322607299694313400246148007034543005047732764396768925287617264535458017328952394046853720202699161676908375277317077231985327746629434591211050732435340643947840946137619863410776417600510336481479066827120483655037262751329483969123295311484042563939482712272631297561031800445926141904787523680233929987909083624754857852491218745188794320118543467988222377999719377957043706229877844601695936095058033632579242315251652894134654019079071529693942161808104512052052335539592917359981867031509875015144765795590349742614922611978226734036590599003771126394892769877053208572856183769035090935386405403749957929921023080666976917561 : ℕ).divisors.card = 379 := by
    rw [← hb, h_379]
  exact ⟨_, candidate_of_prime_power_window
    (n := 143641) (p := 379) (m := 379) (b := 531644552129370769941499685760173677145090657701836584188326291695974538771122479812251513580569364796940032500475839356326121059324925802169016205005289023550718211230965826178405596476544887149875912651100331557151071447337973046958456100061130136001453451963294459197717569364606565070105436060517435506381415770115479671995644456572903705322607299694313400246148007034543005047732764396768925287617264535458017328952394046853720202699161676908375277317077231985327746629434591211050732435340643947840946137619863410776417600510336481479066827120483655037262751329483969123295311484042563939482712272631297561031800445926141904787523680233929987909083624754857852491218745188794320118543467988222377999719377957043706229877844601695936095058033632579242315251652894134654019079071529693942161808104512052052335539592917359981867031509875015144765795590349742614922611978226734036590599003771126394892769877053208572856183769035090935386405403749957929921023080666976917561) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_146689 : ∃ W, Candidate 146689 W := by
  have hq : Nat.Prime 2610966057441253263707571801566579634464751958224543080939947780678851174934725848563968668407310704960835509138381201044386422976501305483028720626631853785900783289817232375979112271540555632737555169063532271173195715438640914560639462971238788047104789012503460732094910305135663346148562359594904891386987273241782054404104375143537022057177320681579989855252981475003242381313 := by
    refine prime_of_literal_certificate 36625534813717439828765628944394708430384271074657531041630990845169541536343139229646322158382530125132408885628311335217696234389825692780681592691955490432678047159541410417359845799979768 633 3 2610966057441253263707571801566579634464751958224543080939947780678851174934725848563968668407310704960835509138381201044386422976501305483028720626631853785900783289817232375979112271540555632737555169063532271173195715438640914560639462971238788047104789012503460732094910305135663346148562359594904891386987273241782054404104375143537022057177320681579989855252981475003242381313 1305483028720626631853785900783289817232375979112271540469973890339425587467362924281984334203655352480417754569190600522193211488250652741514360313315926892950391644908616187989556135770277816368777584531766135586597857719320457280319731485619394023552394506251730366047455152567831673074281179797452445693493636620891027202052187571768511028588660340789994927626490737501621190656
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_383 : (383 ^ 382 : ℕ).divisors.card = 383 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 383)]
  have hb : (383 ^ 382 : ℕ) = 605245621060929214923587095892470095149700963191274605929747323033010667444386861859080877543478527560745531650741219431653594292634291739677357342127152245224021366559974160619227170130017142552191105878518528596455011153462702783230383943919111696398603894881613845672485851897147195863926804431469685767341687618269221149140490142848112183598136589951529335405239840108851521990785474101685073265141252691677761501307337858555367819076203699364391042625813741192805604254837782315919815219536257739179971262078047734184064375469886482549042366531631571125015291962058025157965096736037385693692928880020095050583466177762998073223609463241949575943894572399651917444010028040064075260039047204438268633289373131454406208967532533124681221317467707236486999273112499043870056877745909456053265361287569576123308826814893935859234604730052199506287331520991483040925795739415504368241304484031199786801500481280935718334816503474560433100524239568203421728986337066518145464878637548289 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (605245621060929214923587095892470095149700963191274605929747323033010667444386861859080877543478527560745531650741219431653594292634291739677357342127152245224021366559974160619227170130017142552191105878518528596455011153462702783230383943919111696398603894881613845672485851897147195863926804431469685767341687618269221149140490142848112183598136589951529335405239840108851521990785474101685073265141252691677761501307337858555367819076203699364391042625813741192805604254837782315919815219536257739179971262078047734184064375469886482549042366531631571125015291962058025157965096736037385693692928880020095050583466177762998073223609463241949575943894572399651917444010028040064075260039047204438268633289373131454406208967532533124681221317467707236486999273112499043870056877745909456053265361287569576123308826814893935859234604730052199506287331520991483040925795739415504368241304484031199786801500481280935718334816503474560433100524239568203421728986337066518145464878637548289 : ℕ).divisors.card = 383 := by
    rw [← hb, h_383]
  exact ⟨_, candidate_of_prime_power_window
    (n := 146689) (p := 383) (m := 383) (b := 605245621060929214923587095892470095149700963191274605929747323033010667444386861859080877543478527560745531650741219431653594292634291739677357342127152245224021366559974160619227170130017142552191105878518528596455011153462702783230383943919111696398603894881613845672485851897147195863926804431469685767341687618269221149140490142848112183598136589951529335405239840108851521990785474101685073265141252691677761501307337858555367819076203699364391042625813741192805604254837782315919815219536257739179971262078047734184064375469886482549042366531631571125015291962058025157965096736037385693692928880020095050583466177762998073223609463241949575943894572399651917444010028040064075260039047204438268633289373131454406208967532533124681221317467707236486999273112499043870056877745909456053265361287569576123308826814893935859234604730052199506287331520991483040925795739415504368241304484031199786801500481280935718334816503474560433100524239568203421728986337066518145464878637548289) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem witness_151321 : ∃ W, Candidate 151321 W := by
  have hq : Nat.Prime 2570694087403598971722365038560411311053984575835475578406169665809768637532133676092544987146529562982005141388174807197943444730077120822622107969151670951156812339331619537275064267352185095394712366878246487517522545521784151648218945880386130727153920396434575551916979953625389179926178643993424147400973883277819663964397109388257406293507213199357445100040806027246767875962175489 := by
    refine prime_of_literal_certificate 35215445838823956294227074343527005665662093864460742661834906947149979937588925743479227051184198862080536539995489339121690376394057379536373940595424347374366595191256527629561026222565349268 643 7 2570694087403598971722365038560411311053984575835475578406169665809768637532133676092544987146529562982005141388174807197943444730077120822622107969151670951156812339331619537275064267352185095394712366878246487517522545521784151648218945880386130727153920396434575551916979953625389179926178643993424147400973883277819663964397109388257406293507213199357445100040806027246767875962175489 1285347043701799485861182519280205655526992287917737789203084832904884318766066838046272493573264781491002570694087403598971722365038560411311053984575835475578406169665809768637532133676092547697356183439123243758761272760892075824109472940193065363576960198217287775958489976812694589963089321996712073700486941638909831982198554694128703146753606599678722550020403013623383937981087744
      (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) ?_
    reduce_mod_char
  have h_389 : (389 ^ 388 : ℕ).divisors.card = 389 := by
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num : Nat.Prime 389)]
  have hb : (389 ^ 388 : ℕ) = 795143136152860093601780645405471059528325827756187201443855631466296739597939450143773908358897047932045856176471310195560756909755659071798547039975879863979405955638273434196637647755523617031001574602183294954065566803517128784444908991659696312156552232768510489892914698852926074133374070078229336994154451451896007817919658619772582300718723632388461338711460824224140231303182102366830613049567018739798062265369462535976670850876698859429078395844562475896056315072220350973504537965435459165828059006185782271242430474901919727640258677819283523015471194944767483701246030328387262099639868785453477513064173166360432231585630199924432361630368499542837629720621312525519931947196355790379841892977025254305914744961520833669906647008053430077248980143331165825192592225019269581221261302634569930080182169199025943668988479374463004448175346871576705467142712945363736209724813898828137546542378888410775557441169586935160551639575170880533853607041143978558152624499789437100024754715331578481 := by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num
  have hcard : (795143136152860093601780645405471059528325827756187201443855631466296739597939450143773908358897047932045856176471310195560756909755659071798547039975879863979405955638273434196637647755523617031001574602183294954065566803517128784444908991659696312156552232768510489892914698852926074133374070078229336994154451451896007817919658619772582300718723632388461338711460824224140231303182102366830613049567018739798062265369462535976670850876698859429078395844562475896056315072220350973504537965435459165828059006185782271242430474901919727640258677819283523015471194944767483701246030328387262099639868785453477513064173166360432231585630199924432361630368499542837629720621312525519931947196355790379841892977025254305914744961520833669906647008053430077248980143331165825192592225019269581221261302634569930080182169199025943668988479374463004448175346871576705467142712945363736209724813898828137546542378888410775557441169586935160551639575170880533853607041143978558152624499789437100024754715331578481 : ℕ).divisors.card = 389 := by
    rw [← hb, h_389]
  exact ⟨_, candidate_of_prime_power_window
    (n := 151321) (p := 389) (m := 389) (b := 795143136152860093601780645405471059528325827756187201443855631466296739597939450143773908358897047932045856176471310195560756909755659071798547039975879863979405955638273434196637647755523617031001574602183294954065566803517128784444908991659696312156552232768510489892914698852926074133374070078229336994154451451896007817919658619772582300718723632388461338711460824224140231303182102366830613049567018739798062265369462535976670850876698859429078395844562475896056315072220350973504537965435459165828059006185782271242430474901919727640258677819283523015471194944767483701246030328387262099639868785453477513064173166360432231585630199924432361630368499542837629720621312525519931947196355790379841892977025254305914744961520833669906647008053430077248980143331165825192592225019269581221261302634569930080182169199025943668988479374463004448175346871576705467142712945363736209724813898828137546542378888410775557441169586935160551639575170880533853607041143978558152624499789437100024754715331578481) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)
    (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) hcard hq (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num) (by (try simp (discharger := decide) only [chunk_pow]); all_goals norm_num)⟩

private theorem no_small_divisors {p m : ℕ} (hp : 5 ≤ p) (hm : p ≤ m)
    (hmin : ∀ q ∈ (p * m).primeFactors, p ≤ q) :
    ∀ d : Fin p, 2 ≤ d.val → ¬ d.val ∣ p * m := by
  intro d hd hdiv
  have hpos : 0 < p * m := Nat.mul_pos (by omega) (by omega)
  have hprime := Nat.minFac_prime (n := d.val) (by omega)
  have hqdvd := (Nat.minFac_dvd d.val).trans hdiv
  have hqmem := hprime.mem_primeFactors hqdvd hpos.ne'
  have hqd := Nat.le_of_dvd (by omega : 0 < d.val) (Nat.minFac_dvd d.val)
  have hdp := d.isLt
  have hqp := hmin d.val.minFac hqmem
  omega

private theorem small_square_divisor {p m : ℕ} (hp : 5 ≤ p) (hpm : p ≤ m)
    (hm : m < 396) (hs : ¬ Squarefree (p * m)) :
    ∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ p * m := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨d, hd, hdiv⟩ := hs
  have hpos : 0 < p * m := Nat.mul_pos (by omega) (by omega)
  have hbound : d * d ≤ m * m := (Nat.le_of_dvd hpos hdiv).trans
    (Nat.mul_le_mul_right m hpm)
  have hdm : d ≤ m := by
    by_contra! h
    exact (not_lt_of_ge hbound)
      (Nat.mul_lt_mul_of_pos_left h (by omega : 0 < d) |>.trans_le' (Nat.mul_le_mul_right m h.le))
  exact ⟨⟨d, hdm.trans_lt hm⟩, hd.two_le, by simpa only [pow_two] using hdiv⟩


set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem finite_5 (m : Fin 396) (hm : 5 ≤ m.val)
    (small : ∀ d : Fin 5, 2 ≤ d.val → ¬ d.val ∣ 5 * m.val)
    (square : ∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 5 * m.val) :
    ∃ W, Candidate (5 * m.val) W := by
  have table : ∀ j : Fin 396, 5 ≤ j.val →
      (∀ d : Fin 5, 2 ≤ d.val → ¬ d.val ∣ 5 * j.val) →
      (∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 5 * j.val) →
      j.val ∈ ([5, 25, 35, 49, 55, 65, 85, 95, 115, 121, 125, 145, 155, 169, 175, 185, 205, 215, 235, 245, 265, 275, 289, 295, 305, 325, 335, 343, 355, 361, 365, 385, 395] : List ℕ) := by decide
  have h := table m hm small square
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact witness_25
  · rw [h]; exact witness_125
  · rw [h]; exact witness_175
  · rw [h]; exact witness_245
  · rw [h]; exact witness_275
  · rw [h]; exact witness_325
  · rw [h]; exact witness_425
  · rw [h]; exact witness_475
  · rw [h]; exact witness_575
  · rw [h]; exact witness_605
  · rw [h]; exact witness_625
  · rw [h]; exact witness_725
  · rw [h]; exact witness_775
  · rw [h]; exact witness_845
  · rw [h]; exact witness_875
  · rw [h]; exact witness_925
  · rw [h]; exact witness_1025
  · rw [h]; exact witness_1075
  · rw [h]; exact witness_1175
  · rw [h]; exact witness_1225
  · rw [h]; exact witness_1325
  · rw [h]; exact witness_1375
  · rw [h]; exact witness_1445
  · rw [h]; exact witness_1475
  · rw [h]; exact witness_1525
  · rw [h]; exact witness_1625
  · rw [h]; exact witness_1675
  · rw [h]; exact witness_1715
  · rw [h]; exact witness_1775
  · rw [h]; exact witness_1805
  · rw [h]; exact witness_1825
  · rw [h]; exact witness_1925
  · rw [h]; exact witness_1975

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem finite_7 (m : Fin 396) (hm : 7 ≤ m.val)
    (small : ∀ d : Fin 7, 2 ≤ d.val → ¬ d.val ∣ 7 * m.val)
    (square : ∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 7 * m.val) :
    ∃ W, Candidate (7 * m.val) W := by
  have table : ∀ j : Fin 396, 7 ≤ j.val →
      (∀ d : Fin 7, 2 ≤ d.val → ¬ d.val ∣ 7 * j.val) →
      (∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 7 * j.val) →
      j.val ∈ ([7, 49, 77, 91, 119, 121, 133, 161, 169, 203, 217, 259, 287, 289, 301, 329, 343, 361, 371] : List ℕ) := by decide
  have h := table m hm small square
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact witness_49
  · rw [h]; exact witness_343
  · rw [h]; exact witness_539
  · rw [h]; exact witness_637
  · rw [h]; exact witness_833
  · rw [h]; exact witness_847
  · rw [h]; exact witness_931
  · rw [h]; exact witness_1127
  · rw [h]; exact witness_1183
  · rw [h]; exact witness_1421
  · rw [h]; exact witness_1519
  · rw [h]; exact witness_1813
  · rw [h]; exact witness_2009
  · rw [h]; exact witness_2023
  · rw [h]; exact witness_2107
  · rw [h]; exact witness_2303
  · rw [h]; exact witness_2401
  · rw [h]; exact witness_2527
  · rw [h]; exact witness_2597

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem finite_11 (m : Fin 396) (hm : 11 ≤ m.val)
    (small : ∀ d : Fin 11, 2 ≤ d.val → ¬ d.val ∣ 11 * m.val)
    (square : ∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 11 * m.val) :
    ∃ W, Candidate (11 * m.val) W := by
  have table : ∀ j : Fin 396, 11 ≤ j.val →
      (∀ d : Fin 11, 2 ≤ d.val → ¬ d.val ∣ 11 * j.val) →
      (∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 11 * j.val) →
      j.val ∈ ([11, 121, 143, 169, 187, 209, 253, 289, 319, 341, 361] : List ℕ) := by decide
  have h := table m hm small square
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact witness_121
  · rw [h]; exact witness_1331
  · rw [h]; exact witness_1573
  · rw [h]; exact witness_1859
  · rw [h]; exact witness_2057
  · rw [h]; exact witness_2299
  · rw [h]; exact witness_2783
  · rw [h]; exact witness_3179
  · rw [h]; exact witness_3509
  · rw [h]; exact witness_3751
  · rw [h]; exact witness_3971

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem finite_13 (m : Fin 396) (hm : 13 ≤ m.val)
    (small : ∀ d : Fin 13, 2 ≤ d.val → ¬ d.val ∣ 13 * m.val)
    (square : ∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 13 * m.val) :
    ∃ W, Candidate (13 * m.val) W := by
  have table : ∀ j : Fin 396, 13 ≤ j.val →
      (∀ d : Fin 13, 2 ≤ d.val → ¬ d.val ∣ 13 * j.val) →
      (∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 13 * j.val) →
      j.val ∈ ([13, 169, 221, 247, 289, 299, 361, 377] : List ℕ) := by decide
  have h := table m hm small square
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · rw [h]; exact witness_169
  · rw [h]; exact witness_2197
  · rw [h]; exact witness_2873
  · rw [h]; exact witness_3211
  · rw [h]; exact witness_3757
  · rw [h]; exact witness_3887
  · rw [h]; exact witness_4693
  · rw [h]; exact witness_4901

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem finite_17 (m : Fin 396) (hm : 17 ≤ m.val)
    (small : ∀ d : Fin 17, 2 ≤ d.val → ¬ d.val ∣ 17 * m.val)
    (square : ∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 17 * m.val) :
    ∃ W, Candidate (17 * m.val) W := by
  have table : ∀ j : Fin 396, 17 ≤ j.val →
      (∀ d : Fin 17, 2 ≤ d.val → ¬ d.val ∣ 17 * j.val) →
      (∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 17 * j.val) →
      j.val ∈ ([17, 289, 323, 361, 391] : List ℕ) := by decide
  have h := table m hm small square
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · rw [h]; exact witness_289
  · rw [h]; exact witness_4913
  · rw [h]; exact witness_5491
  · rw [h]; exact witness_6137
  · rw [h]; exact witness_6647

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem finite_19 (m : Fin 396) (hm : 19 ≤ m.val)
    (small : ∀ d : Fin 19, 2 ≤ d.val → ¬ d.val ∣ 19 * m.val)
    (square : ∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 19 * m.val) :
    ∃ W, Candidate (19 * m.val) W := by
  have table : ∀ j : Fin 396, 19 ≤ j.val →
      (∀ d : Fin 19, 2 ≤ d.val → ¬ d.val ∣ 19 * j.val) →
      (∃ d : Fin 396, 2 ≤ d.val ∧ d.val ^ 2 ∣ 19 * j.val) →
      j.val ∈ ([19, 361] : List ℕ) := by decide
  have h := table m hm small square
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · rw [h]; exact witness_361
  · rw [h]; exact witness_6859

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem square_candidate (p : Fin 396) (hp : p.val.Prime) (hle : 20 ≤ p.val) :
    ∃ W, Candidate (p.val * p.val) W := by
  have table : ∀ j : Fin 396, j.val.Prime → 20 ≤ j.val → j.val ∈ ([23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389] : List ℕ) :=
    by decide
  have h := table p hp hle
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact witness_529
  · rw [h]; exact witness_841
  · rw [h]; exact witness_961
  · rw [h]; exact witness_1369
  · rw [h]; exact witness_1681
  · rw [h]; exact witness_1849
  · rw [h]; exact witness_2209
  · rw [h]; exact witness_2809
  · rw [h]; exact witness_3481
  · rw [h]; exact witness_3721
  · rw [h]; exact witness_4489
  · rw [h]; exact witness_5041
  · rw [h]; exact witness_5329
  · rw [h]; exact witness_6241
  · rw [h]; exact witness_6889
  · rw [h]; exact witness_7921
  · rw [h]; exact witness_9409
  · rw [h]; exact witness_10201
  · rw [h]; exact witness_10609
  · rw [h]; exact witness_11449
  · rw [h]; exact witness_11881
  · rw [h]; exact witness_12769
  · rw [h]; exact witness_16129
  · rw [h]; exact witness_17161
  · rw [h]; exact witness_18769
  · rw [h]; exact witness_19321
  · rw [h]; exact witness_22201
  · rw [h]; exact witness_22801
  · rw [h]; exact witness_24649
  · rw [h]; exact witness_26569
  · rw [h]; exact witness_27889
  · rw [h]; exact witness_29929
  · rw [h]; exact witness_32041
  · rw [h]; exact witness_32761
  · rw [h]; exact witness_36481
  · rw [h]; exact witness_37249
  · rw [h]; exact witness_38809
  · rw [h]; exact witness_39601
  · rw [h]; exact witness_44521
  · rw [h]; exact witness_49729
  · rw [h]; exact witness_51529
  · rw [h]; exact witness_52441
  · rw [h]; exact witness_54289
  · rw [h]; exact witness_57121
  · rw [h]; exact witness_58081
  · rw [h]; exact witness_63001
  · rw [h]; exact witness_66049
  · rw [h]; exact witness_69169
  · rw [h]; exact witness_72361
  · rw [h]; exact witness_73441
  · rw [h]; exact witness_76729
  · rw [h]; exact witness_78961
  · rw [h]; exact witness_80089
  · rw [h]; exact witness_85849
  · rw [h]; exact witness_94249
  · rw [h]; exact witness_96721
  · rw [h]; exact witness_97969
  · rw [h]; exact witness_100489
  · rw [h]; exact witness_109561
  · rw [h]; exact witness_113569
  · rw [h]; exact witness_120409
  · rw [h]; exact witness_121801
  · rw [h]; exact witness_124609
  · rw [h]; exact witness_128881
  · rw [h]; exact witness_134689
  · rw [h]; exact witness_139129
  · rw [h]; exact witness_143641
  · rw [h]; exact witness_146689
  · rw [h]; exact witness_151321

theorem finite_cases (p m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpm : p ≤ m) (hm : m < 396) (hmin : ∀ q ∈ (p * m).primeFactors, p ≤ q)
    (hs : ¬ Squarefree (p * m)) : ∃ W, Candidate (p * m) W := by
  have small := no_small_divisors hp5 hpm hmin
  by_cases hlarge : 20 ≤ p
  · have hprime : m.Prime := by
      rw [Nat.prime_def_le_sqrt]
      refine ⟨by omega, ?_⟩
      intro d hd hdm hdiv
      have hsq := Nat.le_sqrt'.mp hdm
      have hd20 : d < 20 := by
        by_contra! h
        have h400 : 400 ≤ d ^ 2 := Nat.pow_le_pow_left h 2
        omega
      exact small ⟨d, hd20.trans_le hlarge⟩ hd (hdiv.trans (dvd_mul_left m p))
    have hpmeq : p = m := by
      by_contra! h
      exact hs <| (Nat.squarefree_mul ((Nat.coprime_primes hp hprime).mpr h)).mpr
        ⟨hp.squarefree, hprime.squarefree⟩
    subst m
    exact square_candidate ⟨p, hm⟩ hp hlarge
  interval_cases p <;> norm_num at hp
  · exact finite_5 ⟨m, hm⟩ hpm small (small_square_divisor hp5 hpm hm hs)
  · exact finite_7 ⟨m, hm⟩ hpm small (small_square_divisor hp5 hpm hm hs)
  · exact finite_11 ⟨m, hm⟩ hpm small (small_square_divisor hp5 hpm hm hs)
  · exact finite_13 ⟨m, hm⟩ hpm small (small_square_divisor hp5 hpm hm hs)
  · exact finite_17 ⟨m, hm⟩ hpm small (small_square_divisor hp5 hpm hm hs)
  · exact finite_19 ⟨m, hm⟩ hpm small (small_square_divisor hp5 hpm hm hs)

theorem exact_target_of_bound (bound : (∀ x : ℝ, (2 : ℝ) ^ 626 ≤ x →
      |Chebyshev.theta x - x| ≤ x / (5 * Real.log x ^ 2))) :
    type_of% @OMA.S_oeis_a182749.main :=
  schoenfield_of_bound_and_finite bound finite_cases

end A182749


namespace OMA.R_oeis_a182749_R3

/-- The lower half of the explicit Chebyshev estimate at the archived cutoff. -/
def H1 : Prop := ∀ x : ℝ, (2 : ℝ) ^ 626 ≤ x →
  x - x / (5 * Real.log x ^ 2) ≤ Chebyshev.theta x

/-- The upper half of the explicit Chebyshev estimate at the archived cutoff. -/
def H2 : Prop := ∀ x : ℝ, (2 : ℝ) ^ 626 ≤ x →
  Chebyshev.theta x ≤ x + x / (5 * Real.log x ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182749.main := by
  intro lower upper
  apply A182749.exact_target_of_bound
  intro x hx
  exact abs_le.mpr ⟨by linarith [lower x hx], by linarith [upper x hx]⟩

end OMA.R_oeis_a182749_R3
