import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2
-- Credit: @e-zl

/-!
# Four possible intersections in the repeated-11 branch

Free ordinary divisors of q+1 occur only once in the balance. For each
excluded pattern a finite divisor enumeration bounds the eligible small primes.
Weights for their increasing supplier chains, followed by uniform geometric
tails, fall strictly short of the required residual product.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (tail_bound zleaf_bound facts prime_dvd_prime_pow exists_child two_mul_le path_bound
   one_add_le_B B_step B_nonneg B_anti zleaf_form five_dvd_two_pow_add_one)

/- The path and fibre estimates below specialize the merged repeated-17 residual-prime
   bounds to 11. The core, obstruction certificates and numerical bounds are specific to 11. -/
private theorem balance_q {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith


/-- Bound the weight of numbers with successor a power of two times a fixed odd part. -/
private theorem one_fiber {Q : Finset ℕ} {u b : ℕ} (hb : 4 ≤ b)
    (lo : ∀ x ∈ Q, b ≤ x) (form : ∀ x ∈ Q, ∃ k, x + 1 = 2 ^ k * u) :
    ∏ x ∈ Q, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ ((b : ℚ) + 1) / ((b : ℚ) - 3) := by
  apply tail_bound Q.card Q b rfl hb lo
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := form x hx
  obtain ⟨l, hl⟩ := form y hy
  have hkl : k < l := by
    by_contra! hn
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    omega
  have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hkl)
  rw [pow_succ, Nat.mul_right_comm (2 ^ k) 2 u, ← hk, ← hl] at this
  omega

/-- Separate the finitely many low powers of 11 and bound all remaining powers together. -/
private theorem smooth_tail {S : Finset ℕ} {l : ℕ} (hl : 1 ≤ l)
    (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (form : ∀ p ∈ S, ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 11 ^ j)
    (lo : ∀ p ∈ S, ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 11 ^ j → b j ≤ p) :
    ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
      ((11 : ℚ) ^ l / (11 ^ l - 3)) := by
  classical
  choose! K J spec using form
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let low := S.filter (fun p => J p < l)
  have small : ∏ x ∈ low, B x ≤
      ∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := Finset.range l)
      (fun p (hp : p ∈ low) => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
    apply Finset.prod_le_prod
    · intro j _
      apply Finset.prod_nonneg
      intro p hp
      exact B_nonneg (prime p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.one_le
    · intro j hj
      apply one_fiber (u := 11 ^ j) (hb j (Finset.mem_range.mp hj))
      · intro p hp
        obtain ⟨hp', hpJ⟩ := Finset.mem_filter.mp hp
        have hpS := (Finset.mem_filter.mp hp').1
        exact lo p hpS (K p) j (Finset.mem_range.mp hj) (hpJ ▸ (spec p hpS).2)
      · intro p hp
        obtain ⟨hp', hpJ⟩ := Finset.mem_filter.mp hp
        exact ⟨K p, hpJ ▸ (spec p (Finset.mem_filter.mp hp').1).2⟩
  have large := zleaf_bound (z := 11) (by decide) l hl
      (S.filter (fun p => ¬ J p < l)) (fun p hp => by
        obtain ⟨hpS, hj⟩ := Finset.mem_filter.mp hp
        exact ⟨K p, J p, (spec p hpS).1, Nat.le_of_not_gt hj, (spec p hpS).2⟩)
  change (∏ p ∈ S, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => J p < l)]
  apply mul_le_mul small large
  · exact Finset.prod_nonneg fun p hp => B_nonneg (prime p (Finset.mem_filter.mp hp).1).1.one_le
  · apply Finset.prod_nonneg
    intro j hj
    have h : (4 : ℚ) ≤ b j := by exact_mod_cast hb j (Finset.mem_range.mp hj)
    exact div_nonneg (by linarith) (by linarith)

/-- Follow a decreasing odd-prime-divisor path within the primes left after removing a core.
A path either reaches a pure 2,11 successor or uses one of the available core primes.
Each available prime can end at most one path. -/
private theorem residual_weight_slots {a e l : ℕ} {H : Finset ℕ} (W : ℕ → ℚ) (hH : ∀ p ∈ H, 1 ≤ W p) {P C D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 11 ^ e * ∏ p ∈ P, p)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D)
    (base : ∀ p ∈ P \ C, 1 + 1 / (p : ℚ) ≤ W p)
    (upper : ∀ p ∈ P \ C, W p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hstep : ∀ p ∈ P \ C, ∀ q ∈ P \ C, p ∣ q + 1 →
      (1 + 1 / (p : ℚ)) * W q ≤ W p)
    (F : ℕ → ℚ) (hF : ∀ d ∈ D, 1 ≤ F d)
    (cost : ∀ p ∈ P \ C, ∀ d ∈ D, d ∣ p + 1 → W p ≤ F d)
    (hl : 1 ≤ l) (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (lo : ∀ p ∈ P \ C, p ∉ H → ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 11 ^ j → b j ≤ p) :
    ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) ≤
      ((∏ p ∈ H, W p) * ((∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
       ((11 : ℚ) ^ l / (11 ^ l - 3)))) * (∏ d ∈ D, F d) := by
  classical
  let Q := P \ C
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have prime (p : ℕ) (hp : p ∈ Q) := hP p (Finset.mem_sdiff.mp hp).1
  obtain ⟨close, _, unique, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  obtain ⟨g, hg⟩ := exists_child ({11} : Finset ℕ)
  have neOne {p : ℕ} (h : g p ∈ Q) : g p ≠ 1 := (prime _ h).1.ne_one
  have step (p : ℕ) (hp : p ∈ Q) (hc : g p ∈ Q) : 2 * g p ≤ p + 1 :=
    two_mul_le (prime _ hc).1 (prime _ hc).2 (prime _ hp).1 (prime _ hp).2 (hg p).1
  have inj {p r : ℕ} (hp : p ∈ Q) (hr : r ∈ Q) (hn : g p ≠ 1) (eq : g p = g r) : p = r := by
    obtain ⟨hc, h2, h11⟩ := (hg p).2.2.1 hn
    exact unique _ hc h2 h11 p (Finset.mem_sdiff.mp hp).1 r (Finset.mem_sdiff.mp hr).1
      (hg p).1 (eq ▸ (hg r).1)
  let L := Q.filter (fun p => g p ∉ Q)
  have nonneg (p : ℕ) (hp : p ∈ Q) : 0 ≤ W p := (by positivity : (0 : ℚ) ≤ 1 + 1 / (p : ℚ)).trans (base p hp)
  have path : ∏ p ∈ Q, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ L, W p :=
    path_bound g W Q.card Q rfl (fun p hp => (prime p hp).1.pos)
      (fun p hp hc => by have := step p hp hc; have := (prime _ hc).1.two_le; omega)
      (fun _ hp _ hr hc eq => inj hp hr (neOne hc) eq)
      base (fun p hp hc => hstep _ hc _ hp (hg p).1)
  let S := L.filter (fun p => g p = 1)
  let X := L.filter (fun p => ¬ g p = 1)
  have toQ {p : ℕ} (hp : p ∈ L) : p ∈ Q := (Finset.mem_filter.mp hp).1
  have toS {p : ℕ} (hp : p ∈ S) : p ∈ Q := toQ (Finset.mem_filter.mp hp).1
  have toX {p : ℕ} (hp : p ∈ X) : p ∈ Q := toQ (Finset.mem_filter.mp hp).1
  have form (p : ℕ) (hp : p ∈ S) : ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 11 ^ j := by
    have hleaf := (hg p).2.1 (Finset.mem_filter.mp hp).2
    by_cases pow2 : ∃ k : ℕ, p + 1 = 2 ^ k
    · obtain ⟨k, hk⟩ := pow2
      exact ⟨k, 0, by
        by_contra! h
        have hz : k = 0 := by omega
        have := (prime p (toS hp)).1.pos
        simp [hz] at hk
        omega, by simpa using hk⟩
    · obtain ⟨k, j, hk, _, hj⟩ := zleaf_form (by decide : Nat.Prime 11) (by decide)
          (prime p (toS hp)).1 (prime p (toS hp)).2 hleaf pow2
      exact ⟨k, j, hk, hj⟩
  have label (p : ℕ) (hpX : p ∈ X) : g p ∈ D := by
    obtain ⟨hpL, hn⟩ := Finset.mem_filter.mp hpX
    obtain ⟨hc, h2, h11⟩ := (hg p).2.2.1 hn
    have hgp := close (g p) hc h2 h11 p (Finset.mem_sdiff.mp (toX hpX)).1 (hg p).1
    have hcC : g p ∈ C := by
      by_contra hno
      exact (Finset.mem_filter.mp hpL).2 (Finset.mem_sdiff.mpr ⟨hgp, hno⟩)
    exact available p (toX hpX) (g p) hcC (hg p).1
  have assign : Set.InjOn g ↑X := fun p hp r hr eq =>
    inj (toX hp) (toX hr) (Finset.mem_filter.mp (show p ∈ X from hp)).2 eq
  have xweight : ∏ p ∈ X, W p ≤ ∏ d ∈ D, F d := by
    calc
      ∏ p ∈ X, W p ≤ ∏ p ∈ X, F (g p) :=
        Finset.prod_le_prod (fun p hp => nonneg p (toX hp))
          (fun p hp => cost p (toX hp) (g p) (label p hp) (hg p).1)
      _ = ∏ d ∈ X.image g, F d := (Finset.prod_image assign).symm
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro d hd
          obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
          exact label p hp
        · intro d hd
          obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
          exact zero_le_one.trans (hF _ (label p hp))
        · exact fun d hd _ => hF d hd
  let G := S.filter (fun p => p ∈ H)
  let N := S.filter (fun p => p ∉ H)
  have hn : ∏ p ∈ N, B p ≤ _ := smooth_tail hl b hb
    (fun p hp => prime p (toS (Finset.mem_filter.mp hp).1))
    (fun p hp => form p (Finset.mem_filter.mp hp).1)
    (fun p hp => lo p (toS (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2)
  have hur : ∏ p ∈ N, W p ≤ ∏ p ∈ N, B p := Finset.prod_le_prod
    (fun p hp => nonneg p (toS (Finset.mem_filter.mp hp).1))
    (fun p hp => upper p (toS (Finset.mem_filter.mp hp).1))
  have hg₀ : ∏ p ∈ G, W p ≤ ∏ p ∈ H, W p := by
    apply Finset.prod_le_prod_of_subset_of_one_le (fun p hp => (Finset.mem_filter.mp hp).2)
    · intro p hp
      exact nonneg p (toS (Finset.mem_filter.mp hp).1)
    · exact fun p hp _ => hH p hp
  have sw := mul_le_mul hg₀ (hur.trans hn)
    (Finset.prod_nonneg fun p (hp : p ∈ N) => nonneg p (toS (Finset.mem_filter.mp hp).1))
    (Finset.prod_nonneg fun p hp => (zero_le_one.trans (hH p hp)))
  change (∏ p ∈ S.filter (fun p => p ∈ H), W p) * (∏ p ∈ S.filter (fun p => ¬p ∈ H), W p) ≤ _ at sw
  rw [Finset.prod_filter_mul_prod_filter_not S] at sw
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => g p = 1)]
  exact mul_le_mul sw xweight
    (Finset.prod_nonneg fun p hp => nonneg p (toX hp))
    (le_trans (Finset.prod_nonneg fun p hp => nonneg p (toS hp)) sw)

private theorem composite_of_divisor {p : ℕ} {witnesses : Finset ℕ}
    (h : ∃ d ∈ witnesses, 1 < d ∧ d < p ∧ d ∣ p) : ¬ p.Prime := by
  obtain ⟨d, _, h1, h2, hd⟩ := h
  intro prime
  rcases (Nat.dvd_prime prime).mp hd with eq | eq <;> omega

/-- A finite check of the low powers suffices because every remaining power of two
already exceeds the proposed bound. -/
private theorem fiber_floor_ex {t l : ℕ} {H : Finset ℕ} {b : ℕ → ℕ}
    (witnesses : Finset ℕ)
    (cap : ∀ j < l, b j < 2 ^ 24)
    (table : ∀ k : Fin 24, ∀ j : Fin l, let p := 2 ^ k.val * 11 ^ j.val - 1
      t < p → p ∉ H → p < b j.val → ∃ d ∈ witnesses, 1 < d ∧ d < p ∧ d ∣ p)
    {p k j : ℕ} (hp : p.Prime) (ht : t < p) (hH : p ∉ H) (hj : j < l)
    (eq : p + 1 = 2 ^ k * 11 ^ j) : b j ≤ p := by
  by_contra! small
  have hk : k < 24 := by
    by_contra! large
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) large
    have hprod := Nat.le_mul_of_pos_right (2 ^ k) (by positivity : 0 < 11 ^ j)
    have := cap j hj
    omega
  have ep : 2 ^ k * 11 ^ j - 1 = p := by omega
  have h := table ⟨k, hk⟩ ⟨j, hj⟩
  dsimp only at h
  rw [ep] at h
  exact composite_of_divisor (h ht hH small) hp

/-- Remove the known components from the exact unitary abundancy identity. -/
private theorem residual_eq {a e : ℕ} {P C : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 11 ^ e * ∏ p ∈ P, p)
    (sub : C ⊆ P) (core : R * (∏ p ∈ C, (1 + 1 / (p : ℚ))) = 2) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (11 : ℚ) ^ e) *
      ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = R := by
  have eq := balance_q hP (by positivity : 0 < 11 ^ e) E
  have seed : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    field_simp
    ring
  rw [seed, ← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) sub] at eq
  have pos : 0 < ∏ p ∈ C, (1 + 1 / (p : ℚ)) := Finset.prod_pos fun _ _ => by positivity
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc, eq, core]

/-- Check only divisors below the cutoff. A branch is discarded as soon as its
partial product exceeds the cutoff, independently of the remaining factors. -/
private abbrev checkDivs (cap : ℕ) (test : ℕ → Bool) (parts : List (ℕ × ℕ)) : ℕ → Bool :=
  parts.foldr (fun pe next d => (List.range (pe.2+1)).all (fun k =>
    decide (cap < d*pe.1^k) || next (d*pe.1^k))) test

private theorem checked_divisor {cap n acc : ℕ} (test : ℕ → Bool) (parts : List (ℕ × ℕ))
    (pr : ∀ pe ∈ parts, pe.1.Prime) (hn : acc*n ≤ cap)
    (dv : n ∣ (parts.map (fun pe => pe.1^pe.2)).prod)
    (checked : checkDivs cap test parts acc = true) : test (acc*n) = true := by
  induction parts generalizing n acc with
  | nil =>
    have eq : n=1 := Nat.dvd_one.mp (by simpa using dv)
    simpa [eq] using checked
  | cons pe rest ih =>
    simp only [List.map_cons,List.prod_cons] at dv
    obtain ⟨a,b,ha,hb,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dv
    obtain ⟨k,hk,hpow⟩ := (Nat.dvd_prime_pow (pr pe (by simp))).mp ha
    have posb : 0 < b := by
      apply Nat.pos_of_dvd_of_pos hb
      apply List.prod_pos
      intro t ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact pow_pos (pr v (by simp [hv])).pos _
    have small : acc*pe.1^k ≤ cap := by
      rw [eq,hpow,← Nat.mul_assoc] at hn
      exact (Nat.le_mul_of_pos_right _ posb).trans hn
    have go := List.all_eq_true.mp checked k (List.mem_range.mpr (by omega : k<pe.2+1))
    simp only [Bool.or_eq_true,decide_eq_true_eq] at go
    have sub := ih (fun t ht => pr t (by simp [ht])) (n := b) (acc := acc*pe.1^k)
      (by simpa only [Nat.mul_assoc,← hpow,← eq] using hn) hb (go.resolve_left (by omega))
    simpa only [Nat.mul_assoc,← hpow,← eq] using sub

private theorem closure_table {cap M : ℕ} {C S X : Finset ℕ} (parts : List (ℕ × ℕ))
    (divs : List ℕ)
    (pr : ∀ pe ∈ parts, pe.1.Prime) (prod : (parts.map (fun pe => pe.1^pe.2)).prod=M)
    (test : checkDivs (cap+1) (fun n => let p := n-1
      decide (p ∈ S ∨ p ∈ C ∨ p ∈ X ∨ p = 13 ∨ p < 2 ∨
        ∃ d ∈ divs, 1<d ∧ d<p ∧ d ∣ p)) parts 1 = true) :
    ∀ k : Fin (cap/2+1), let p := 2*k.val+1
      p+1 ∣ M → p ≤ cap → p.Prime → p ∉ C → p ∉ X → p ≠ 13 → p ∈ S := by
  intro k p dvd hp pp nc nx ne
  rw [← prod] at dvd
  have h := checked_divisor _ parts pr (by omega : 1*(p+1)≤cap+1) dvd test
  simp only [one_mul,Nat.add_sub_cancel,decide_eq_true_eq] at h
  rcases h with good | c | x | eq | low | ⟨d,_,lo,hi,dd⟩
  · exact good
  · exact (nc c).elim
  · exact (nx x).elim
  · exact (ne eq).elim
  · have := pp.two_le
    omega
  · rcases (Nat.dvd_prime pp).mp dd with h | h <;> omega


private abbrev B (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)
private abbrev fiberBase (_j : ℕ) : ℕ := 10000000
private abbrev exceptions : Finset ℕ := {5323,8191,117127,131071,524287,7496191}
private abbrev lowPure : Finset ℕ := {3,7,31,43,127,241,967}

/-- A support prime below the cutoff must occur in the certified list. The proper
ordinary prime divisors of its successor have already been classified by induction.
The power bounds on 2 and 11 follow from the cutoff alone. -/
private theorem small_support {a e cap M : ℕ} {P C D S X : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ex : 13 ∉ P) (excluded : ∀ p ∈ X, p ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (available : ∀ p ∈ P \ C, ∀ d ∈ C, d ∣ p+1 → d ∈ D)
    (upper : cap ≤ 2000000) (evenM : 2^22 ∣ M) (elevenM : 11^7 ∣ M)
    (slots : ∀ r ∈ D, r ∣ M) (res : ∀ r ∈ S, r ∣ M)
    (table : ∀ k : Fin (cap/2+1), let p := 2*k.val+1
      p+1 ∣ M → p ≤ cap → p.Prime → p ∉ C → p ∉ X → p ≠ 13 → p ∈ S) :
    ∀ p, p ≤ cap → p ∈ P \ C → p ∈ S := by
  obtain ⟨close, _, _, _, _, square, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp mem
    obtain ⟨inp,outC⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨prime,ne2⟩ := hP p inp
    have dvd : p+1 ∣ M := by
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
      intro r k pr dv
      have small := Nat.le_of_dvd (by omega : 0 < p+1) dv
      by_cases z : k=0
      · simp [z]
      have rd : r ∣ p+1 := (dvd_pow_self r (by omega : k≠0)).trans dv
      by_cases two : r=2
      · subst r
        apply Dvd.dvd.trans _ evenM
        apply pow_dvd_pow
        by_contra! big
        have := Nat.pow_le_pow_right (by decide : 0<2) (show 22≤k by omega)
        norm_num at this
        omega
      by_cases el : r=11
      · subst r
        apply Dvd.dvd.trans _ elevenM
        apply pow_dvd_pow
        by_contra! big
        have := Nat.pow_le_pow_right (by decide : 0<11) (show 7≤k by omega)
        norm_num at this
        omega
      have nz : r ∉ ({11} : Finset ℕ) := by simpa using el
      have h1 : k=1 := by
        by_contra ne
        have hsq : r^2 ∣ p+1 := (pow_dvd_pow r (by omega : 2≤k)).trans dv
        exact square r pr two nz p inp (by simpa [pow_two] using hsq)
      rw [h1,pow_one]
      by_cases inside : r ∈ C
      · exact slots _ (available p mem r inside rd)
      have ir := close r pr two nz p inp rd
      have before := two_mul_le pr two prime ne2 rd
      have r2 := pr.two_le
      exact res _ (ih r (by omega) (by omega) (Finset.mem_sdiff.mpr ⟨ir,inside⟩))
    have odd := prime.odd_of_ne_two ne2
    obtain ⟨k,hk⟩ := odd
    have t := table ⟨k,by omega⟩
    dsimp only at t
    rw [show 2*k+1=p by omega] at t
    exact t dvd hp prime outC (fun m => excluded p m inp) (fun eq => ex (eq ▸ inp))

/-- A table entry bounds the weight of a chain starting at a listed prime. Above the
cutoff the elementary bound B applies. The transition test includes every listed
successor and the smallest possible unlisted successor. -/
private theorem obstruction {a e cap M : ℕ} {P C D S X : Finset ℕ} (W F : ℕ → ℚ) (R : ℚ)
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (incl : C ⊆ P) (ex : 13 ∉ P) (excluded : ∀ p ∈ X, p ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (reserved : ∀ d ∈ C, d ∉ D → d=5 ∨
      (d.Prime ∧ d ≠ 2 ∧ d ≠ 11 ∧ ∃ r ∈ C, d ∣ r+1))
    (lower : 8191 ≤ cap) (upper : cap ≤ 2000000) (evenM : 2^22 ∣ M) (elevenM : 11^7 ∣ M)
    (slots : ∀ r ∈ D, r ∣ M) (res : ∀ r ∈ S, r ∣ M)
    (table : ∀ k : Fin (cap/2+1), let p := 2*k.val+1
      p+1 ∣ M → p ≤ cap → p.Prime → p ∉ C → p ∉ X → p ≠ 13 → p ∈ S)
    (pure : ∀ p ∈ lowPure, p ∉ S)
    (weight : ∀ p ∈ S, 1+1/(p:ℚ) ≤ W p ∧ W p ≤ B p ∧
      (1+1/(p:ℚ))*B (max (cap+1) (2*p-1)) ≤ W p ∧
      ∀ q ∈ S, p ∣ q+1 → (1+1/(p:ℚ))*W q ≤ W p)
    (unit : ∀ p ∈ exceptions, 1 ≤ W p)
    (largeExc : ∀ p ∈ exceptions, cap < p → W p=B p)
    (price : ∀ d ∈ D, 1 ≤ F d ∧ B (cap+1) ≤ F d ∧ ∀ p ∈ S, d ∣ p+1 → W p ≤ F d)
    (coreValue : R*(∏ p ∈ C, (1+1/(p:ℚ)))=2)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6)*
      (((∏ p ∈ exceptions, W p) * ((∏ j ∈ Finset.range 8,
        (((fiberBase j : ℕ) : ℚ)+1)/(((fiberBase j : ℕ) : ℚ)-3)) * ((11:ℚ)^8/(11^8-3)))) *
        (∏ d ∈ D, F d)) < R) : False := by
  obtain ⟨_,_,unique,seed,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  have av (p : ℕ) (hp : p ∈ P \ C) (d : ℕ) (hd : d ∈ C) (dv : d ∣ p+1) : d ∈ D := by
    by_contra out
    obtain ⟨inp,outC⟩ := Finset.mem_sdiff.mp hp
    rcases reserved d hd out with rfl | ⟨pr,n2,n11,r,ir,dr⟩
    · exact seed 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one ha4) p inp dv
    · have eq := unique _ pr n2 (by simpa using n11) p inp r (incl ir) dv dr
      exact outC (eq ▸ ir)
  have small := small_support hP ex excluded E av upper evenM elevenM slots res table
  let V (p : ℕ) := if p ≤ cap then W p else B p
  have prime (p : ℕ) (hp : p ∈ P \ C) := hP p (Finset.mem_sdiff.mp hp).1
  have base (p : ℕ) (hp : p ∈ P \ C) : 1+1/(p:ℚ) ≤ V p := by
    by_cases h : p ≤ cap
    · simpa [V,h] using (weight p (small p h hp)).1
    · simpa [V,h] using one_add_le_B (prime p hp).1.two_le
  have up (p : ℕ) (hp : p ∈ P \ C) : V p ≤ B p := by
    by_cases h : p ≤ cap
    · simpa [V,h] using (weight p (small p h hp)).2.1
    · simp [V,h]
  have step (p : ℕ) (hp : p ∈ P \ C) (q : ℕ) (hq : q ∈ P \ C) (dvd : p ∣ q+1) :
      (1+1/(p:ℚ))*V q ≤ V p := by
    have grow := two_mul_le (prime p hp).1 (prime p hp).2 (prime q hq).1 (prime q hq).2 dvd
    by_cases sm : p ≤ cap
    · obtain ⟨_,_,above,nextW⟩ := weight p (small p sm hp)
      by_cases sq : q ≤ cap
      · simpa [V,sm,sq] using nextW q (small q sq hq) dvd
      · have cmp := B_anti (show 2 ≤ max (cap+1) (2*p-1) by omega)
            (show max (cap+1) (2*p-1) ≤ q by omega)
        simpa [V,sm,sq] using (mul_le_mul_of_nonneg_left cmp (by positivity : (0:ℚ) ≤ 1+1/(p:ℚ))).trans above
    · rw [show V p=B p by simp [V,sm]]
      exact (mul_le_mul_of_nonneg_left (up q hq) (by positivity)).trans (B_step (prime p hp).1.two_le grow)
  have cost (p : ℕ) (hp : p ∈ P \ C) (d : ℕ) (hd : d ∈ D) (dvd : d ∣ p+1) : V p ≤ F d := by
    by_cases h : p ≤ cap
    · simpa [V,h] using (price d hd).2.2 p (small p h hp) dvd
    · simpa [V,h] using (B_anti (show 2≤cap+1 by omega) (show cap+1≤p by omega)).trans (price d hd).2.1
  have excEq (p : ℕ) (hp : p ∈ exceptions) : V p=W p := by
    by_cases sm : p ≤ cap
    · simp [V,sm]
    · simp [V,sm,largeExc p hp (by omega)]
  have w := residual_weight_slots (C := C) (D := D) (H := exceptions) V
    (fun p hp => (excEq p hp).symm ▸ unit p hp) hP E av base up step F (fun d hd => (price d hd).1) cost
    (l := 8) (by decide) fiberBase (by intro j hj; interval_cases j <;> decide)
    (fun p hp nex k j hj feq => fiber_floor_ex (t := 1) (l := 8) (H := exceptions ∪ lowPure)
      {2,3,5,7,17,19,23,41,47,83,229,257,457,743} (by intro j hj; interval_cases j <;> decide)
      (by decide +kernel) (prime p hp).1 (prime p hp).1.one_lt
      (fun m => (Finset.mem_union.mp m).elim nex (fun h =>
        pure p h (small p (by have := (by decide : ∀ r ∈ lowPure, r ≤ 967) p h; omega) hp))) hj feq)
  rw [Finset.prod_congr rfl excEq] at w
  have eq := residual_eq hP E incl coreValue
  have pow2 : (2:ℚ)^20 ≤ 2^a := pow_le_pow_right₀ (by norm_num) (by omega)
  have pow11 : (11:ℚ)^6 ≤ 11^e := pow_le_pow_right₀ (by norm_num) (by omega)
  have s2 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow2) 1
  have s11 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow11) 1
  have nn : (0:ℚ) ≤ ∏ p ∈ P \ C, (1+1/(p:ℚ)) := Finset.prod_nonneg fun p hp => by positivity
  have final := mul_le_mul (mul_le_mul s2 s11 (by positivity) (by positivity)) w nn (by positivity)
  rw [eq] at final
  exact (not_lt_of_ge final) gap

private abbrev core : Finset ℕ := {3,5,7,31,43,61,127,241}
private abbrev hits : Finset ℕ := {223,307,487,601,853,967}

private theorem case_incl {P I : Finset ℕ} (inc : core ⊆ P) (eq : P ∩ hits = I) : core ∪ I ⊆ P := by
  rw [← eq]
  exact Finset.union_subset inc Finset.inter_subset_left

private theorem case_excl {P I : Finset ℕ} (eq : P ∩ hits = I) : ∀ p ∈ hits \ I, p ∉ P := by
  rintro p hp mem
  obtain ⟨h,n⟩ := Finset.mem_sdiff.mp hp
  exact n (eq ▸ Finset.mem_inter.mpr ⟨mem,h⟩)

private theorem remaining_floor {a e L : ℕ} {C P : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (inc : C ⊆ P) (v : R*(∏ p ∈ C, (1+1/(p:ℚ)))=2)
    (bound : 0<L ∧ R < 1+1/((L:ℚ)-1)) : ∀ p ∈ P \ C, L ≤ p := by
  intro p hp
  by_contra! low
  have pp := (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have den : (0:ℚ) < p := by exact_mod_cast pp
  have cmp : (p:ℚ) ≤ (L:ℚ)-1 := by exact_mod_cast (show (p:ℤ) ≤ (L:ℤ)-1 by omega)
  have lower := add_le_add_right (one_div_le_one_div_of_le den cmp) 1
  have all : 1+1/(p:ℚ) ≤ ∏ r ∈ P \ C, (1+1/(r:ℚ)) := by
    rw [← Finset.mul_prod_erase _ (fun r : ℕ => 1+1/(r:ℚ)) hp]
    exact le_mul_of_one_le_right (by positivity)
      (Finset.one_le_prod (fun r _ => le_add_of_nonneg_right (by positivity)))
  have eq := residual_eq hP E inc v
  have x : (1:ℚ) ≤ 1+1/(2:ℚ)^a := le_add_of_nonneg_right (by positivity)
  have y : (1:ℚ) ≤ 1+1/(11:ℚ)^e := le_add_of_nonneg_right (by positivity)
  have prodle := le_mul_of_one_le_left
    (by positivity : 0 ≤ ∏ r ∈ P \ C, (1+1/(r:ℚ))) (one_le_mul_of_one_le_of_one_le x y)
  rw [eq] at prodle
  exact (not_lt_of_ge (lower.trans (all.trans prodle))) bound.2

private theorem excess {a e : ℕ} {C P : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p)
    (incl : C ⊆ P) (v : R * (∏ p ∈ C, (1+1/(p:ℚ)))=2) (low : R<1) : False := by
  have eq := residual_eq hP E incl v
  have a1 : (1:ℚ) ≤ 1+1/(2:ℚ)^a := le_add_of_nonneg_right (by positivity)
  have e1 : (1:ℚ) ≤ 1+1/(11:ℚ)^e := le_add_of_nonneg_right (by positivity)
  have pp : (1:ℚ) ≤ ∏ p ∈ P \ C, (1+1/(p:ℚ)) := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have h := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 e1) pp
  rw [eq] at h
  exact (not_lt_of_ge h) low

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem rejectEmpty {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = ∅) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1231 => 315469/315136
    | 1693 => 3470159/3467264
    | 1777 => 3642233/3639296
    | 1951 => 249917/249728
    | 2683 => 2749087/2747392
    | 3373 => 6911639/6907904
    | 3583 => 28679/28664
    | 5323 => 2662/2661
    | 5503 => 2752/2751
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 7 => 315469/315136
    | 43 => 2752/2751
    | 241 => 6911639/6907904
    | 61 => 249917/249728
    | 127 => 3642233/3639296
    | _ => 1
  apply obstruction (cap := 8192) (M := 2582035624950447583059885335818826405204060589742352236544) (S := {1231,1693,1777,1951,2683,3373,3583,5323,5503,8191}) (D := {7,43,61,127,241})
    W F (2809875635/2791309312) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 2582035624950447583059885335818826405204060589742352236544) [(2, 22), (11, 7), (7, 1), (43, 1), (61, 1), (127, 1), (241, 1), (1231, 1), (1693, 1), (1777, 1), (1951, 1), (2683, 1), (3373, 1), (3583, 1), (5323, 1), (5503, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject223 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {223}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1783 => 5352223/5349000
    | 1951 => 5856244/5852625
    | 2683 => 16104671/16098000
    | 5323 => 31945331/31938000
    | 5503 => 2064086/2063625
    | 8191 => 6144256/6142875
    | 9811 => 58874453/58866000
    | 15493 => 185935747/185916000
    | 15607 => 46825951/46821000
    | 16381 => 196592191/196572000
    | 20983 => 62954623/62949000
    | 29401 => 14701/14700
    | 30271 => 15136/15135
    | 31231 => 15616/15615
    | 42943 => 21472/21471
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 223 => 5352223/5349000
    | 43 => 2064086/2063625
    | 241 => 14701/14700
    | 61 => 5856244/5852625
    | 127 => 185935747/185916000
    | _ => 1
  apply obstruction (cap := 48000) (M := 3189320522368442760830173280928689554419312266196008208405780345004296179695115829248) (S := {1783,1951,2683,5323,5503,8191,9811,15493,15607,16381,20983,29401,30271,31231,42943}) (D := {43,61,127,223,241})
    W F (89514609515/89321897984) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 48000) (M := 3189320522368442760830173280928689554419312266196008208405780345004296179695115829248) [(2, 22), (11, 7), (43, 1), (61, 1), (127, 1), (223, 1), (241, 1), (1783, 1), (1951, 1), (2683, 1), (5323, 1), (5503, 1), (8191, 1), (9811, 1), (15493, 1), (15607, 1), (16381, 1), (20983, 1), (29401, 1), (30271, 1), (31231, 1), (42943, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 67, 73, 97, 107, 109, 127, 181]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject307 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {307}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 613 => 9824307/9806000
    | 1951 => 1952061/1950875
    | 2683 => 21472671/21464000
    | 4903 => 19616613/19612000
    | 5323 => 42593331/42584000
    | 5503 => 1376043/1375750
    | 8191 => 2048064/2047625
    | 15493 => 247911747/247888000
    | 15607 => 62433951/62428000
    | 16381 => 262120191/262096000
    | 20983 => 83938623/83932000
    | 29401 => 470446701/470416000
    | 30271 => 15136473/15135500
    | 31231 => 3904122/3903875
    | 42943 => 21472/21471
    | 58321 => 29161/29160
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 43 => 1376043/1375750
    | 241 => 470446701/470416000
    | 307 => 9824307/9806000
    | 61 => 1952061/1950875
    | 127 => 247911747/247888000
    | _ => 1
  apply obstruction (cap := 64000) (M := 43996121298859904559767886973790643905050237816182240002395151916058166564468699552546816) (S := {613,1951,2683,4903,5323,5503,8191,15493,15607,16381,20983,29401,30271,31231,42943,58321}) (D := {43,61,127,241,307})
    W F (123233117135/122817609728) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 64000) (M := 43996121298859904559767886973790643905050237816182240002395151916058166564468699552546816) [(2, 22), (11, 7), (43, 1), (61, 1), (127, 1), (241, 1), (307, 1), (613, 1), (1951, 1), (2683, 1), (4903, 1), (5323, 1), (5503, 1), (8191, 1), (15493, 1), (15607, 1), (16381, 1), (20983, 1), (29401, 1), (30271, 1), (31231, 1), (42943, 1), (58321, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 61, 67, 71, 73, 97, 107, 109, 127, 137, 149, 181]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject487 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {487}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1231 => 315469/315136
    | 1693 => 3470159/3467264
    | 1777 => 3642233/3639296
    | 3373 => 6911639/6907904
    | 3583 => 28679/28664
    | 5323 => 2662/2661
    | 5503 => 2752/2751
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 487 => 4097/4096
    | 7 => 315469/315136
    | 43 => 2752/2751
    | 241 => 6911639/6907904
    | 127 => 3642233/3639296
    | _ => 1
  apply obstruction (cap := 8192) (M := 3938069842474111929405474289664014649567694559379456) (S := {1231,1693,1777,3373,3583,5323,5503,8191}) (D := {7,43,127,241,487})
    W F (22432941545/22330474496) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 3938069842474111929405474289664014649567694559379456) [(2, 22), (11, 7), (7, 1), (43, 1), (127, 1), (241, 1), (487, 1), (1231, 1), (1693, 1), (1777, 1), (3373, 1), (3583, 1), (5323, 1), (5503, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject601 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {601}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1201 => 2462297/2459648
    | 1951 => 249917/249728
    | 2683 => 2749087/2747392
    | 5323 => 2662/2661
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 601 => 2462297/2459648
    | 241 => 4097/4096
    | 61 => 249917/249728
    | 127 => 4097/4096
    | _ => 1
  apply obstruction (cap := 8192) (M := 25139006649037643477058055668880419848192) (S := {1201,1951,2683,5323,8191}) (D := {61,127,241,601})
    W F (5610416135/5582618624) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 25139006649037643477058055668880419848192) [(2, 22), (11, 7), (61, 1), (127, 1), (241, 1), (601, 1), (1201, 1), (1951, 1), (2683, 1), (5323, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 47]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject853 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {853}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 5323 => 2662/2661
    | 5503 => 2752/2751
    | 6823 => 3412/3411
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 241 => 4097/4096
    | 43 => 2752/2751
    | 853 => 3412/3411
    | 127 => 4097/4096
    | _ => 1
  apply obstruction (cap := 8192) (M := 150215665849275819384434488773793808384) (S := {5323,5503,6823,8191}) (D := {43,127,241,853})
    W F (5613170765/5582618624) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 150215665849275819384434488773793808384) [(2, 22), (11, 7), (43, 1), (127, 1), (241, 1), (853, 1), (5323, 1), (5503, 1), (6823, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 41]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {967}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1231 => 315469/315136
    | 1693 => 3470159/3467264
    | 1777 => 3642233/3639296
    | 1933 => 3961799/3958784
    | 1951 => 249917/249728
    | 2683 => 2749087/2747392
    | 3373 => 6911639/6907904
    | 3583 => 28679/28664
    | 5323 => 2662/2661
    | 5503 => 2752/2751
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 967 => 3961799/3958784
    | 7 => 315469/315136
    | 43 => 2752/2751
    | 241 => 6911639/6907904
    | 61 => 249917/249728
    | 127 => 3642233/3639296
    | _ => 1
  apply obstruction (cap := 8192) (M := 4826369392549251077178951328451244323697887299012891966422646784) (S := {1231,1693,1777,1933,1951,2683,3373,3583,5323,5503,8191}) (D := {7,43,61,127,241,967})
    W F (2717149739045/2701987414016) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 4826369392549251077178951328451244323697887299012891966422646784) [(2, 22), (11, 7), (7, 1), (43, 1), (61, 1), (127, 1), (241, 1), (967, 1), (1231, 1), (1693, 1), (1777, 1), (1933, 1), (1951, 1), (2683, 1), (3373, 1), (3583, 1), (5323, 1), (5503, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject487_601 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {487,601}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1201 => 2462297/2459648
    | 5323 => 2662/2661
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 601 => 2462297/2459648
    | 241 => 4097/4096
    | 127 => 4097/4096
    | 487 => 4097/4096
    | _ => 1
  apply obstruction (cap := 8192) (M := 38341517443715068766315058254839808) (S := {1201,5323,8191}) (D := {127,241,487,601})
    W F (44791355045/44660948992) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 38341517443715068766315058254839808) [(2, 22), (11, 7), (127, 1), (241, 1), (487, 1), (601, 1), (1201, 1), (5323, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject487_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {487,967}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1231 => 924077/923250
    | 1693 => 10164847/10158000
    | 1777 => 10668889/10662000
    | 1933 => 11604967/11598000
    | 3373 => 20245687/20238000
    | 3583 => 1344112/1343625
    | 5323 => 15973331/15969000
    | 5503 => 2064172/2063625
    | 8191 => 4096/4095
    | 9631 => 3612301/3611625
    | 13537 => 6769/6768
    | 15583 => 7792/7791
    | 16381 => 8191/8190
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 967 => 11604967/11598000
    | 487 => 7792/7791
    | 7 => 924077/923250
    | 43 => 2064172/2063625
    | 241 => 20245687/20238000
    | 127 => 10668889/10662000
    | _ => 1
  apply obstruction (cap := 24000) (M := 244977971966638042224944631389939514917412052501275060539630371658421764096) (S := {1231,1693,1777,1933,3373,3583,5323,5503,8191,9631,13537,15583,16381}) (D := {7,43,127,241,487,967})
    W F (21692654474015/21615899312128) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 24000) (M := 244977971966638042224944631389939514917412052501275060539630371658421764096) [(2, 22), (11, 7), (7, 1), (43, 1), (127, 1), (241, 1), (487, 1), (967, 1), (1231, 1), (1693, 1), (1777, 1), (1933, 1), (3373, 1), (3583, 1), (5323, 1), (5503, 1), (8191, 1), (9631, 1), (13537, 1), (15583, 1), (16381, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 67, 137]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject601_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {601,967}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1201 => 2462297/2459648
    | 1933 => 3961799/3958784
    | 1951 => 249917/249728
    | 2683 => 2749087/2747392
    | 5323 => 2662/2661
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 967 => 3961799/3958784
    | 241 => 4097/4096
    | 601 => 2462297/2459648
    | 61 => 249917/249728
    | 127 => 4097/4096
    | _ => 1
  apply obstruction (cap := 8192) (M := 46990107757454302601395165294883638464858816512) (S := {1201,1933,1951,2683,5323,8191}) (D := {61,127,241,601,967})
    W F (5425272402545/5403974828032) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 46990107757454302601395165294883638464858816512) [(2, 22), (11, 7), (61, 1), (127, 1), (241, 1), (601, 1), (967, 1), (1201, 1), (1933, 1), (1951, 1), (2683, 1), (5323, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 47]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject853_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {853,967}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1933 => 3961799/3958784
    | 5323 => 2662/2661
    | 5503 => 2752/2751
    | 6823 => 3412/3411
    | 8191 => 4096/4095
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 967 => 3961799/3958784
    | 43 => 2752/2751
    | 241 => 4097/4096
    | 853 => 3412/3411
    | 127 => 4097/4096
    | _ => 1
  apply obstruction (cap := 8192) (M := 280784774977790703627398175195351898363265024) (S := {1933,5323,5503,6823,8191}) (D := {43,127,241,853,967})
    W F (5427936129755/5403974828032) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 8192) (M := 280784774977790703627398175195351898363265024) [(2, 22), (11, 7), (43, 1), (127, 1), (241, 1), (853, 1), (967, 1), (1933, 1), (5323, 1), (5503, 1), (6823, 1), (8191, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 41]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject307_487 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {307,487}) : False := by
  by_cases h613 : 613 ∈ P
  · have inC : (insert 613 (core ∪ {307,487}) : Finset ℕ) ⊆ P := Finset.insert_subset h613 (case_incl incl eq)
    exact excess hP E inC (R := 1964484738155/1965081755648) (by decide +kernel) (by decide +kernel)
  have omitted : ∀ p ∈ insert 613 (hits \ {307,487}), p ∉ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | m
    · exact h613
    · exact case_excl eq p m
  let W : ℕ → ℚ := fun p => match p with
    | 5323 => 15973331/15969000
    | 5503 => 2064172/2063625
    | 8191 => 4096/4095
    | 15583 => 7792/7791
    | 16381 => 8191/8190
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 487 => 7792/7791
    | 43 => 2064172/2063625
    | 241 => 12001/12000
    | 307 => 12001/12000
    | 127 => 12001/12000
    | _ => 1
  apply obstruction (cap := 24000) (M := 985030419334601563893423066728494806390013952) (S := {5323,5503,8191,15583,16381}) (D := {43,127,241,307,487})
    W F (983844722045/982540877824) ha ha4 he hP (case_incl incl eq) ex omitted E
  case table =>
    apply closure_table (cap := 24000) (M := 985030419334601563893423066728494806390013952) [(2, 22), (11, 7), (43, 1), (127, 1), (241, 1), (307, 1), (487, 1), (5323, 1), (5503, 1), (8191, 1), (15583, 1), (16381, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 67]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem reject487_601_967 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {487,601,967}) : False := by
  let W : ℕ → ℚ := fun p => match p with
    | 1201 => 601001202/600484375
    | 1933 => 483500967/483250000
    | 5323 => 7320514641/7319078125
    | 8191 => 360448/360381
    | 15583 => 243500487/243484375
    | 16381 => 360404/360381
    | 19231 => 4808009616/4807609375
    | 38431 => 600501201/600484375
    | 38461 => 9615519231/9615218750
    | 58321 => 14580529161/14580218750
    | 85711 => 2678505357/2678468750
    | 117127 => 7320514641/7320437500
    | 131071 => 2048004096/2047984375
    | 145441 => 36360572721/36360250000
    | 234211 => 29276558553/29276312500
    | 234733 => 58683617367/58683250000
    | 262111 => 131056/131055
    | 307687 => 19230538461/19230437500
    | 307711 => 4808009616/4807984375
    | 342847 => 5357010714/5356984375
    | 423103 => 6611013222/6610984375
    | 466567 => 29160558321/29160437500
    | 468421 => 117105734211/117105250000
    | 493567 => 7712015424/7711984375
    | 524221 => 262111/262110
    | 524287 => 262144/262143
    | 578881 => 289441/289440
    | 581767 => 290884/290883
    | 676147 => 338074/338073
    | 680767 => 340384/340383
    | 720763 => 360382/360381
    | 933151 => 466576/466575
    | 979423 => 489712/489711
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 487 => 243500487/243484375
    | 967 => 483500967/483250000
    | 241 => 14580529161/14580218750
    | 601 => 601001202/600484375
    | 127 => 338074/338073
    | _ => 1
  apply obstruction (cap := 1000000) (M := 3477548961671860210431019291685386508254926364111098715588094573619879534142430241191922032728876201875712576700920178558687501700794830719807791442703238640751824627652910458252244222225414094848) (S := {1201,1933,5323,8191,15583,16381,19231,38431,38461,58321,85711,117127,131071,145441,234211,234733,262111,307687,307711,342847,423103,466567,468421,493567,524221,524287,578881,581767,676147,680767,720763,933151,979423}) (D := {127,241,487,601,967})
    W F (43313240328515/43231798624256) ha ha4 he hP (case_incl incl eq) ex (case_excl eq) E
  case table =>
    apply closure_table (cap := 1000000) (M := 3477548961671860210431019291685386508254926364111098715588094573619879534142430241191922032728876201875712576700920178558687501700794830719807791442703238640751824627652910458252244222225414094848) [(2, 22), (11, 7), (127, 1), (241, 1), (487, 1), (601, 1), (967, 1), (1201, 1), (1933, 1), (5323, 1), (8191, 1), (15583, 1), (16381, 1), (19231, 1), (38431, 1), (38461, 1), (58321, 1), (85711, 1), (117127, 1), (131071, 1), (145441, 1), (234211, 1), (234733, 1), (262111, 1), (307687, 1), (307711, 1), (342847, 1), (423103, 1), (466567, 1), (468421, 1), (493567, 1), (524221, 1), (524287, 1), (578881, 1), (581767, 1), (676147, 1), (680767, 1), (720763, 1), (933151, 1), (979423, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 67, 73, 79, 89, 97, 101, 109, 139, 157, 163, 181, 229, 257, 271, 293, 359, 383, 433, 773]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
private theorem force613 {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) (eq : P ∩ hits = {307,967}) : 613 ∈ P := by
  by_contra h613
  have omitted : ∀ p ∈ insert 613 (hits \ {307,967}), p ∉ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | m
    · exact h613
    · exact case_excl eq p m
  let W : ℕ → ℚ := fun p => match p with
    | 1933 => 15472967/15464000
    | 1951 => 1952122/1950875
    | 2683 => 10736671/10732000
    | 5323 => 21297331/21292000
    | 5503 => 688043/687875
    | 8191 => 4096/4095
    | 15493 => 123959747/123944000
    | 15607 => 31217951/31214000
    | 16381 => 8191/8190
    | 20983 => 10492/10491
    | 29401 => 14701/14700
    | 30271 => 15136/15135
    | 31231 => 15616/15615
    | 117127 => 58564/58563
    | 131071 => 65536/65535
    | 524287 => 262144/262143
    | 7496191 => 3748096/3748095
    | _ => 1
  let F : ℕ → ℚ := fun p => match p with
    | 967 => 15472967/15464000
    | 43 => 688043/687875
    | 241 => 14701/14700
    | 307 => 16001/16000
    | 61 => 1952122/1950875
    | 127 => 123959747/123944000
    | _ => 1
  apply obstruction (cap := 32000) (M := 10925290866055590083184971772459381949552064890755995702921090905788739148054528) (S := {1933,1951,2683,5323,5503,8191,15493,15607,16381,20983,29401,30271,31231}) (D := {43,61,127,241,307,967})
    W F (119166424269545/118887446216704) ha ha4 he hP (case_incl incl eq) ex omitted E
  case table =>
    apply closure_table (cap := 32000) (M := 10925290866055590083184971772459381949552064890755995702921090905788739148054528) [(2, 22), (11, 7), (43, 1), (61, 1), (127, 1), (241, 1), (307, 1), (967, 1), (1933, 1), (1951, 1), (2683, 1), (5323, 1), (5503, 1), (8191, 1), (15493, 1), (15607, 1), (16381, 1), (20983, 1), (29401, 1), (30271, 1), (31231, 1)] [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 67, 73, 109]
    ·
      intro pe member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
    · decide +kernel
    · decide +kernel
  all_goals decide +kernel

private abbrev patterns : Finset (Finset ℕ) := {{223,487},{223,967},{307,967},{307,487,967}}

/-- Every possible support has one of these four intersections. -/
theorem four_patterns {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (ex : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) : P ∩ hits ∈ patterns := by
  classical
  let I := P ∩ hits
  have sub : I ∈ hits.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  have tbl := (by decide +kernel : ∀ I ∈ hits.powerset, I ∈ patterns ∨
    (∃ d ∈ ({7,43,61} : Finset ℕ), ∃ p ∈ I, ∃ q ∈ I, p≠q ∧ d ∣ p+1 ∧ d ∣ q+1) ∨
    I = {223,487,967} ∨ I = ∅ ∨ I = {223} ∨ I = {307} ∨ I = {487} ∨ I = {601} ∨ I = {853} ∨ I = {967} ∨ I = {487,601} ∨ I = {487,967} ∨ I = {601,967} ∨ I = {853,967} ∨ I = {307,487} ∨ I = {487,601,967}) I sub
  rcases tbl with ok | clash | above | b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8 | b9 | b10 | b11 | b12
  · exact ok
  · obtain ⟨d,hd,p,hp,q,hq,ne,dp,dq⟩ := clash
    obtain ⟨pr,n2,n11⟩ := (by decide : ∀ r ∈ ({7,43,61} : Finset ℕ), r.Prime ∧ r≠2 ∧ r ∉ ({11} : Finset ℕ)) d hd
    have un := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.1
    exact (ne (un d pr n2 n11 p (Finset.mem_inter.mp hp).1 q (Finset.mem_inter.mp hq).1 dp dq)).elim
  · have inc := case_incl incl above
    have eq := residual_eq (R := 691065992529335/691708777988096) hP E inc (by decide +kernel)
    have q2 : (1:ℚ) ≤ 1+1/(2:ℚ)^a := le_add_of_nonneg_right (by positivity)
    have q11 : (1:ℚ) ≤ 1+1/(11:ℚ)^e := le_add_of_nonneg_right (by positivity)
    have pp : (1:ℚ) ≤ ∏ p ∈ P \ (core ∪ {223,487,967}), (1+1/(p:ℚ)) :=
      Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
    have h := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le q2 q11) pp
    rw [eq] at h
    norm_num at h
  · exact (rejectEmpty ha ha4 he hP incl ex E b0).elim
  · exact (reject223 ha ha4 he hP incl ex E b1).elim
  · exact (reject307 ha ha4 he hP incl ex E b2).elim
  · exact (reject487 ha ha4 he hP incl ex E b3).elim
  · exact (reject601 ha ha4 he hP incl ex E b4).elim
  · exact (reject853 ha ha4 he hP incl ex E b5).elim
  · exact (reject967 ha ha4 he hP incl ex E b6).elim
  · exact (reject487_601 ha ha4 he hP incl ex E b7).elim
  · exact (reject487_967 ha ha4 he hP incl ex E b8).elim
  · exact (reject601_967 ha ha4 he hP incl ex E b9).elim
  · exact (reject853_967 ha ha4 he hP incl ex E b10).elim
  · exact (reject307_487 ha ha4 he hP incl ex E b11).elim
  · exact (reject487_601_967 ha ha4 he hP incl ex E b12).elim
/-- Every simple prime congruent to three modulo four has a unique larger
supplier. Both distinguished factors are one plus a square. -/
private abbrev linked (P : Finset ℕ) : Prop :=
  ∀ r ∈ P, r % 4 = 3 → ∃! q, q ∈ P ∧ 2*r ≤ q+1 ∧ r ∣ q+1

private theorem linked_of_balance {a e : ℕ} {P : Finset ℕ} (ha : Even a) (he : Even e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (zP : 11 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) : linked P := by
  intro r hr h3
  obtain ⟨pr,n2⟩ := hP r hr
  have nz : r ∉ ({11} : Finset ℕ) := by simpa using (show r ≠ 11 from fun eq => zP (eq ▸ hr))
  have rhs := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hr).mul_left (2^(a+1)*11^e)
  rw [← E] at rhs
  rcases pr.dvd_mul.mp rhs with distinguished | prod
  · rcases pr.dvd_mul.mp distinguished with binary | other
    · have m := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
        pr n2 ha (by simpa only [Nat.add_comm] using binary : r ∣ 1+2^a)
      omega
    · have m := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
        pr n2 he other
      omega
  · obtain ⟨q,hq,dv⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp prod
    refine ⟨q,⟨hq,two_mul_le pr n2 (hP q hq).1 (hP q hq).2 dv,dv⟩,?_⟩
    rintro t ⟨ht,_,hd⟩
    exact (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.1 r pr n2 nz t ht q hq hd dv


private abbrev seven : Finset ℕ := {223,307,487,601,613,853,967}
private abbrev fullPatterns : Finset (Finset ℕ) := {{223,487},{223,967},{307,613,967},{307,487,967}}

/-- The support contains exactly one of 223 and 307. In the latter case 967 occurs,
and exactly one of 487 and 613 occurs. -/
theorem support_patterns {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a%4=2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (excl : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) : P ∩ seven ∈ fullPatterns := by
  classical
  have pat := four_patterns ha ha4 he hP incl excl E
  have merge : P ∩ seven = (P ∩ hits) ∪ (P ∩ {613}) := by
    rw [show seven = hits ∪ {613} by decide, Finset.inter_union_distrib_left]
  have in613 (h : 613 ∈ P) : P ∩ ({613} : Finset ℕ) = {613} := Finset.inter_eq_right.mpr (by simpa using h)
  have out613 (h : 613 ∉ P) : P ∩ ({613} : Finset ℕ) = ∅ := by
    ext r
    simp only [Finset.mem_inter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
    rintro hp rfl
    exact h hp
  have consume (h : 613 ∈ P) : 307 ∈ P ∩ hits := by
    have cl := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).1
    exact Finset.mem_inter.mpr ⟨cl 307 (by norm_num1) (by decide) (by decide) 613 h (by decide),by decide⟩
  simp only [patterns,Finset.mem_insert,Finset.mem_singleton] at pat
  rcases pat with pat | pat | pat | pat
  · have no : 613 ∉ P := by
      intro h
      have bad := consume h
      rw [pat] at bad
      exact (by decide : 307 ∉ ({223,487} : Finset ℕ)) bad
    rw [merge,pat,out613 no]
    decide
  · have no : 613 ∉ P := by
      intro h
      have bad := consume h
      rw [pat] at bad
      exact (by decide : 307 ∉ ({223,967} : Finset ℕ)) bad
    rw [merge,pat,out613 no]
    decide
  · rw [merge,pat,in613 (force613 ha ha4 he hP incl excl E pat)]
    decide
  · have no : 613 ∉ P := by
      intro hp
      have inc := Finset.insert_subset hp (case_incl incl pat)
      exact excess hP E inc (R := 1899656741795885/1902199139467264) (by decide +kernel) (by decide +kernel)
    rw [merge,pat,out613 no]
    decide

/-- The uniform gap estimate with 223 supplying seven. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 194 ≤ e → (e%4=2 ∨ 8192 ∣ e) →
    64 ≤ a → a%4=2 → (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    (∀ r ∈ P, r % 4 = 3 → ∃! q, q ∈ P ∧ 2*r ≤ q+1 ∧ r ∣ q+1) →
    (∀ q ∈ P, 7 ∣ q+1 → q=223) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) ∈ ({{223,487},{223,967}} : Finset (Finset ℕ))) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {223,487} → ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ), 9626 ≤ r) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {223,967} → ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ), 892 ≤ r) →
    (487 ∈ P → 8192 ∣ e) →
    (∏ p ∈ P, p) ≤ D * (2*(∏ p ∈ P, p) - ∏ p ∈ P, (p+1))

/-- The uniform gap estimate with 307 supplying seven. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 194 ≤ e → (e%4=2 ∨ 8192 ∣ e) →
    64 ≤ a → a%4=2 → (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    (∀ r ∈ P, r % 4 = 3 → ∃! q, q ∈ P ∧ 2*r ≤ q+1 ∧ r ∣ q+1) →
    (∀ q ∈ P, 7 ∣ q+1 → q=307) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) ∈ ({{307,613,967},{307,487,967}} : Finset (Finset ℕ))) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {307,613,967} → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ), 1401 ≤ r) →
    (P ∩ ({223,307,487,601,613,853,967} : Finset ℕ) = {307,487,967} → ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ), 3418 ≤ r) →
    (487 ∈ P → 8192 ∣ e) →
    (∏ p ∈ P, p) ≤ D * (2*(∏ p ∈ P, p) - ∏ p ∈ P, (p+1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨D1,h1⟩ ⟨D2,h2⟩
  refine ⟨max D1 D2,?_⟩
  intro a e P he cls ha ha4 hP zP incl excl E
  have ea : Even a := Nat.even_iff.mpr (by omega)
  have ee : Even e := Nat.even_iff.mpr (by rcases cls with m | ⟨k,hk⟩ <;> omega)
  have link := linked_of_balance ea ee hP zP E
  have f := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  have exp61 (hit : 487 ∈ P) : 8192 ∣ e := by
    rcases cls with c | d
    · have hd : 61 ∣ 1+11^e := (by decide : 61 ∣ 1+11^2).trans
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (e0 := 2) c)
      exact (f.2.2.2.2.2.2.2 61 (by decide) (by decide) (by decide) hd 487 hit (by decide)).elim
    · exact d
  have pattern := support_patterns ha ha4 he hP incl excl E
  have split := (by decide +kernel : ∀ I ∈ fullPatterns,
    (I ∈ ({{223,487},{223,967}} : Finset (Finset ℕ))) ∨
    (I ∈ ({{307,613,967},{307,487,967}} : Finset (Finset ℕ)))) _ pattern
  rcases split with g | g
  · have hit := (by decide : ∀ I ∈ ({{223,487},{223,967}} : Finset (Finset ℕ)), 223 ∈ I) _ g
    have inp := (Finset.mem_inter.mp hit).1
    have single := fun q (hq : q ∈ P) (dv : 7 ∣ q+1) => f.2.2.1 7 (by decide) (by decide) (by decide) q hq 223 inp dv (by decide)
    have floor0 (ids : P ∩ seven = {223,487}) : ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ), 9626 ≤ r := by
      have inc : ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ) ⊆ P := by
        intro r hr
        rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,223,241,487} : Finset ℕ), r ∈ core ∨ r ∈ ({223,487} : Finset ℕ)) r hr with h | h
        · exact incl h
        · rw [← ids] at h
          exact (Finset.mem_inter.mp h).1
      exact remaining_floor hP E inc (R := 714649423505/714575183872) (by decide +kernel) (by decide +kernel)
    have floor1 (ids : P ∩ seven = {223,967}) : ∀ r ∈ P \ ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ), 892 ≤ r := by
      have inc : ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ) ⊆ P := by
        intro r hr
        rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,223,241,967} : Finset ℕ), r ∈ core ∨ r ∈ ({223,967} : Finset ℕ)) r hr with h | h
        · exact incl h
        · rw [← ids] at h
          exact (Finset.mem_inter.mp h).1
      exact remaining_floor hP E inc (R := 86560627401005/86463597248512) (by decide +kernel) (by decide +kernel)
    exact (h1 a e P he cls ha ha4 hP zP incl excl E link single g floor0 floor1 exp61).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have hit := (by decide : ∀ I ∈ ({{307,613,967},{307,487,967}} : Finset (Finset ℕ)), 307 ∈ I) _ g
    have inp := (Finset.mem_inter.mp hit).1
    have single := fun q (hq : q ∈ P) (dv : 7 ∣ q+1) => f.2.2.1 7 (by decide) (by decide) (by decide) q hq 307 inp dv (by decide)
    have floor0 (ids : P ∩ seven = {307,613,967}) : ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ), 1401 ≤ r := by
      have inc : ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ) ⊆ P := by
        intro r hr
        rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,241,307,613,967} : Finset ℕ), r ∈ core ∨ r ∈ ({307,613,967} : Finset ℕ)) r hr with h | h
        · exact incl h
        · rw [← ids] at h
          exact (Finset.mem_inter.mp h).1
      exact remaining_floor hP E inc (R := 237944684290655/237774892433408) (by decide +kernel) (by decide +kernel)
    have floor1 (ids : P ∩ seven = {307,487,967}) : ∀ r ∈ P \ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ), 3418 ≤ r := by
      have inc : ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ) ⊆ P := by
        intro r hr
        rcases (by decide : ∀ r ∈ ({3,5,7,31,43,61,127,241,307,487,967} : Finset ℕ), r ∈ core ∨ r ∈ ({307,487,967} : Finset ℕ)) r hr with h | h
        · exact incl h
        · rw [← ids] at h
          exact (Finset.mem_inter.mp h).1
      exact remaining_floor hP E inc (R := 951377846217515/951099569733632) (by decide +kernel) (by decide +kernel)
    exact (h2 a e P he cls ha ha4 hP zP incl excl E link single g floor0 floor1 exp61).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
