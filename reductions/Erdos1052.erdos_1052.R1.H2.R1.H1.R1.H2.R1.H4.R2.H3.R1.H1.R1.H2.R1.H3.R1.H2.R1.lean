import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2
-- Credit: @e-zl

/-!
# Six forced alternatives for the repeated prime 11

Remove the eight known simple primes from the exact unitary balance. If all six
candidates are absent, the remaining prime-divisor paths terminate either at one
of five free core primes or at a number of the form 2^u 11^v - 1. The explicit
upper bound for their product is strictly below the required residual abundancy.
The remaining gap estimates may therefore assume one of the two cases below.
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
    (cap : ∀ j < l, b j < 2 ^ 20)
    (table : ∀ k : Fin 20, ∀ j : Fin l, let p := 2 ^ k.val * 11 ^ j.val - 1
      t < p → p ∉ H → p < b j.val → ∃ d ∈ witnesses, 1 < d ∧ d < p ∧ d ∣ p)
    {p k j : ℕ} (hp : p.Prime) (ht : t < p) (hH : p ∉ H) (hj : j < l)
    (eq : p + 1 = 2 ^ k * 11 ^ j) : b j ≤ p := by
  by_contra! small
  have hk : k < 20 := by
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

private abbrev core : Finset ℕ := {3,5,7,31,43,61,127,241}
private abbrev free : Finset ℕ := {7,43,61,127,241}
private abbrev hits : Finset ℕ := {223,307,487,601,853,967}
private abbrev outside : Finset ℕ := {13,17,19,23,29,37,41,47,53,67,71,73,79,83,97,103,131,137,139,157,173,197,199,211,227,229,271,307,331,337,367,379,439}
private abbrev bw (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def floorAt : ℕ → ℕ
  | 7 => 1231
  | 43 => 5503
  | 61 => 1951
  | 127 => 1777
  | 241 => 3373
  | _ => 4
private def fiberFloor : ℕ → ℕ
  | 0 => 131071
  | 4 => 117127
  | _ => 1000000
private abbrev exceptions : Finset ℕ := {5323,8191}

private abbrev bad (p : ℕ) : Prop :=
  ¬ p.Prime ∨ 3 ∣ p+1 ∨ 5 ∣ p+1 ∨ 31 ∣ p+1 ∨
  (∃ r ∈ free, r*r ∣ p+1) ∨ ∃ r ∈ outside, r < p ∧ r ∣ p+1


/-- One explicit divisor is enough for every rejection. Packing 32 witnesses
per numeral lets the kernel check the tables with small integer operations. -/
private abbrev cert (p w : ℕ) : Prop :=
  p < 2 ∨ (1 < w ∧ w < p ∧ w ∣ p) ∨
  ((w=3 ∨ w=5 ∨ w=31) ∧ w ∣ p+1) ∨
  (w ∈ free ∧ w*w ∣ p+1) ∨ (w ∈ outside ∧ w < p ∧ w ∣ p+1)

private theorem cert_bad {p w : ℕ} (h : cert p w) : bad p := by
  rcases h with low | ⟨lo,hi,dv⟩ | ⟨k,dv⟩ | ⟨hr,dv⟩ | ⟨hr,lt,dv⟩
  · exact Or.inl (fun hp => (Nat.not_le_of_gt low) hp.two_le)
  · left
    intro hp
    rcases (Nat.dvd_prime hp).mp dv with h | h <;> omega
  · rcases k with rfl | rfl | rfl
    · exact Or.inr (Or.inl dv)
    · exact Or.inr (Or.inr (Or.inl dv))
    · exact Or.inr (Or.inr (Or.inr (Or.inl dv)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨w,hr,dv⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w,hr,lt,dv⟩))))

private def smallBlock : ℕ → ℕ
  | 0 => 4080043722538801230544903038010944985708399893728991271681980560576847429496974411740217344
  | 1 => 6261910263224557950732632122850455384826666110798174603812140737213725954951998376892784708610
  | 2 => 10433704242562696109666740793214466176632254209064721437189619663455247145681229232061544403970
  | 3 => 4084022308430090379197413840736231075996482863289015128582356203936326406359955909755542530
  | 4 => 6262005749289742904948078489445952915437983112245246342872974283454139037383633007628307663874
  | 5 => 6261854563037257158967723566214633994317539239424692766032479397258767672792733546336003038210
  | 6 => 4099936651995196314737357867241395413032214300771331699624379269180700252545694945935197186
  | 7 => 6261870477365645167801273495766588229401664879858408920498653909681676572914449865792987073538
  | 8 => 14605553922217140420108625630229836633461723888316942525181727350880848072213569801991990807554
  | 9 => 22949253281154190351964529075907210674204163605702618378375740539650045104441682039345625711618
  | 10 => 6261858541607971332921851413982985547199768008542576828075761061920972177094844816225556499458
  | 11 => 6261854563025874347901349589610821724660004868998064496875641388918085194344307472466224090114
  | 12 => 10433712199726890119511275117302691072384446523046821704679450542527362770077613657716133204994
  | 13 => 6261858541607971332921847963122976188376470877897210230840571397320279991613074277131823877122
  | 14 => 6261854563025874344282846800928235565823097791676900404233568264038133212073379939655650118658
  | 15 => 14605553922088135067602763597556433603402639832001866566349090634449672325537818552197300892674
  | 16 => 6262387693539099896269358044008410526479927925116369148372969842915492881709121143694535166978
  | 17 => 10433704242574078935207125924489384898742548265169747265859320601738894674072049889900895409154
  | 18 => 39636655977872191364916304488123529853503315066903648287254912420899388731521310775873466549250
  | 19 => 6261862520197656886395241265576725553295342586796211439897117264008901521488230743403650878466
  | 20 => 22949253281192132828759600908737367783099899953928538436442121678966563082323523263958374943746
  | 21 => 39636651999286300117380444399600832747242818725582456901003964432434957026785233950560896762882
  | 22 => 6262578665680852630240601399729426320535331203012632387563072784439526765929987294570781608962
  | 23 => 27121102960694806128377847873279510779542565217495314461688876339998549104600366747158751226882
  | 24 => 35464802319753272605465665503279337492380717049388227933809329166058941102491056061362586260482
  | 25 => 6261858541607971332922017055882144484272105773812091484293620431923512607959846161143199435778
  | 26 => 6261854563025874329808835646252192637360984900197831510958593661073153042754372771975876582402
  | 27 => 10433736071242237792888587560824039645643789756951832870404742047482501847310675093344089019394
  | 28 => 6261858541626942708822489848561428003872409900660497818046022506134557277832436005177464458242
  | 29 => 14605553922091929339164389185998397112887466442290953134119559804931608923984681991017546648578
  | 30 => 2311474710994516994
  | _ => 0

private theorem smallCert : ∀ k : Fin 968, let p := k.val
    p ∉ core → p ∉ hits → p ≠ 13 → cert p ((smallBlock (k.val/32) / 1024^(k.val%32))%1024) := by decide +kernel

private theorem small_table : ∀ k : Fin 968, let p := k.val
    p ∉ core → p ∉ hits → p ≠ 13 → bad p := by
  intro k p x y z
  exact cert_bad (smallCert k x y z)

private def slot7Block : ℕ → ℕ
  | 0 => 4194261059690423170155550652903496907742959341461761305058215470819654953646841342497904396288
  | 1 => 4235001779217094365171377471837277533313614840889555411029579560334992267559192602234527418368
  | 2 => 4177964810733132536673695688966973913498067827239338600633732621420854400484856575784379222019
  | 3 => 4177964771879723196710841725627612346199663011912478776679324027499346421786513191902064412683
  | 4 => 4182038843832397726931931561218223802920503103228745841173055668609058285237649620015359461381
  | 5 => 2858679501385896521596666316563426659240249347
  | _ => 0

private theorem slot7Cert : ∀ k : Fin 176, let p := 7*k.val-1
    967 < p → p < 1231 → cert p ((slot7Block (k.val/32) / 1024^(k.val%32))%1024) := by decide +kernel

private theorem slot7 : ∀ k : Fin 176, let p := 7*k.val-1
    967 < p → p < 1231 → bad p := by
  intro k p x y
  exact cert_bad (slot7Cert k x y)

private def slot43Block : ℕ → ℕ
  | 0 => 4177964771879747281465403087396221882451482603230692280763043752014467112602199730324826490880
  | 1 => 4182038843832397726949600045345980979690511246488507707921632809261207273917134414426888210437
  | 2 => 4177964775765159172853973179000112374290322148653065478392060265013913544438718101213745776643
  | 3 => 4177964771879732460085048099182359769212121852356737600922332228611910149998625898292663289859
  | _ => 0

private theorem slot43Cert : ∀ k : Fin 128, let p := 43*k.val-1
    967 < p → p < 5503 → cert p ((slot43Block (k.val/32) / 1024^(k.val%32))%1024) := by decide +kernel

private theorem slot43 : ∀ k : Fin 128, let p := 43*k.val-1
    967 < p → p < 5503 → bad p := by
  intro k p x y
  exact cert_bad (slot43Cert k x y)

private def slot61Block : ℕ → ℕ
  | 0 => 4235001779217098070500564578457812716077972458029064706619741295067951141907608885621934786560
  | _ => 0

private theorem slot61Cert : ∀ k : Fin 32, let p := 61*k.val-1
    967 < p → p < 1951 → cert p ((slot61Block (k.val/32) / 1024^(k.val%32))%1024) := by decide +kernel

private theorem slot61 : ∀ k : Fin 32, let p := 61*k.val-1
    967 < p → p < 1951 → bad p := by
  intro k p x y
  exact cert_bad (slot61Cert k x y)

private def slot127Block : ℕ → ℕ
  | 0 => 2726249219308725450496523845118083467264
  | _ => 0

private theorem slot127Cert : ∀ k : Fin 14, let p := 127*k.val-1
    967 < p → p < 1777 → cert p ((slot127Block (k.val/32) / 1024^(k.val%32))%1024) := by decide +kernel

private theorem slot127 : ∀ k : Fin 14, let p := 127*k.val-1
    967 < p → p < 1777 → bad p := by
  intro k p x y
  exact cert_bad (slot127Cert k x y)

private def slot241Block : ℕ → ℕ
  | 0 => 2731566131291908635319951043018710059008
  | _ => 0

private theorem slot241Cert : ∀ k : Fin 14, let p := 241*k.val-1
    967 < p → p < 3373 → cert p ((slot241Block (k.val/32) / 1024^(k.val%32))%1024) := by decide +kernel

private theorem slot241 : ∀ k : Fin 14, let p := 241*k.val-1
    967 < p → p < 3373 → bad p := by
  intro k p x y
  exact cert_bad (slot241Cert k x y)
private theorem slot_table (d p : ℕ) (hd : d ∈ free) (hfar : 967 < p)
    (dvd : d ∣ p+1) (valid : ¬ bad p) : floorAt d ≤ p := by
  by_contra! low
  obtain ⟨k,hk⟩ := dvd
  simp only [free, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · change p < 1231 at low
    have t := slot7 ⟨k, by omega⟩
    dsimp only at t
    rw [show 7*k-1=p by omega] at t
    exact valid (t hfar low)
  · change p < 5503 at low
    have t := slot43 ⟨k, by omega⟩
    dsimp only at t
    rw [show 43*k-1=p by omega] at t
    exact valid (t hfar low)
  · change p < 1951 at low
    have t := slot61 ⟨k, by omega⟩
    dsimp only at t
    rw [show 61*k-1=p by omega] at t
    exact valid (t hfar low)
  · change p < 1777 at low
    have t := slot127 ⟨k, by omega⟩
    dsimp only at t
    rw [show 127*k-1=p by omega] at t
    exact valid (t hfar low)
  · change p < 3373 at low
    have t := slot241 ⟨k, by omega⟩
    dsimp only at t
    rw [show 241*k-1=p by omega] at t
    exact valid (t hfar low)

/-- If all six candidates are absent, the contribution of the remaining primes
falls strictly short of the abundancy required by the balance equation. -/
theorem forced_prime {a e : ℕ} {P : Finset ℕ}
    (ha : 64 ≤ a) (ha4 : a % 4 = 2) (he : 194 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (incl : core ⊆ P) (excl : 13 ∉ P)
    (E : (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p) :
    ∃ p ∈ hits, p ∈ P := by
  classical
  by_contra! miss
  obtain ⟨close, _, unique, seed, _, square, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  have banned (p : ℕ) (hp : p ∈ P \ core) :
      ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 31 ∣ p+1 := by
    obtain ⟨inP, outC⟩ := Finset.mem_sdiff.mp hp
    refine ⟨?_, seed 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one ha4) p inP, ?_⟩
    · intro d
      have eq := unique 3 (by decide) (by decide) (by decide) p inP 5 (incl (by decide : 5 ∈ core)) d (by decide)
      exact outC (eq ▸ (by decide : 5 ∈ core))
    · intro d
      have eq := unique 31 (by decide) (by decide) (by decide) p inP 61 (incl (by decide : 61 ∈ core)) d (by decide)
      exact outC (eq ▸ (by decide : 61 ∈ core))
  have valid (p : ℕ) (hp : p ∈ P \ core)
      (earlier : ∀ r, r < p → r ≤ 967 → r ∈ P \ core → False) : ¬ bad p := by
    obtain ⟨inP, _⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨n3,n5,n31⟩ := banned p hp
    rintro (np | d | d | d | ⟨r,hr,d⟩ | ⟨r,hr,lt,d⟩)
    · exact np (hP p inP).1
    · exact n3 d
    · exact n5 d
    · exact n31 d
    · obtain ⟨pr,n2,n11⟩ := (by decide +kernel :
        ∀ r ∈ free, r.Prime ∧ r ≠ 2 ∧ r ∉ ({11} : Finset ℕ)) r hr
      exact square r pr n2 n11 p inP d
    · obtain ⟨pr,n2,n11,nC,cap⟩ := (by decide +kernel :
        ∀ r ∈ outside, r.Prime ∧ r ≠ 2 ∧ r ∉ ({11} : Finset ℕ) ∧ r ∉ core ∧ r ≤ 967) r hr
      exact earlier r lt cap (Finset.mem_sdiff.mpr ⟨close r pr n2 n11 p inP d,nC⟩)
  have noneSmall (p : ℕ) : p ≤ 967 → p ∈ P \ core → False := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro cap hp
      obtain ⟨inP,outC⟩ := Finset.mem_sdiff.mp hp
      have notHit : p ∉ hits := fun h => miss p h inP
      have ne13 : p ≠ 13 := fun h => excl (h ▸ inP)
      exact valid p hp ih (small_table ⟨p,by omega⟩ outC notHit ne13)
  have far (p : ℕ) (hp : p ∈ P \ core) : 967 < p := by
    by_contra! low
    exact noneSmall p low hp
  have av (p : ℕ) (hp : p ∈ P \ core) (c : ℕ) (hc : c ∈ core) (dvd : c ∣ p+1) : c ∈ free := by
    by_contra nf
    have small := (by decide : ∀ c ∈ core, c ∉ free → c = 3 ∨ c = 5 ∨ c = 31) c hc nf
    obtain ⟨n3,n5,n31⟩ := banned p hp
    rcases small with rfl | rfl | rfl <;> contradiction
  have pr (p : ℕ) (hp : p ∈ P \ core) := hP p (Finset.mem_sdiff.mp hp).1
  have eq := residual_eq (R := 2809875635/2791309312) hP E incl (by decide +kernel)
  have weight := residual_weight_slots (C := core) (D := free) (H := exceptions)
    bw (by decide +kernel) hP E av
    (fun p hp => one_add_le_B (pr p hp).1.two_le) (fun _ _ => le_rfl)
    (fun p hp q hq dv => B_step (pr p hp).1.two_le
      (two_mul_le (pr p hp).1 (pr p hp).2 (pr q hq).1 (pr q hq).2 dv))
    (fun d => bw (floorAt d)) (by decide +kernel)
    (fun p hp d hd dv => B_anti
      ((by decide : ∀ d ∈ free, 2 ≤ floorAt d) d hd)
      (slot_table d p hd (far p hp) dv (valid p hp (fun r _ => noneSmall r))))
    (l := 6) (by decide) fiberFloor (by intro j hj; interval_cases j <;> decide)
    (fun p hp nex k j hj feq => fiber_floor_ex (t := 967) (l := 6) (H := exceptions)
      {2,3,5,7,17,23,41,229} (by intro j hj; interval_cases j <;> decide)
      (by decide +kernel) (pr p hp).1 (far p hp) nex hj feq)
  have pow2 : (2 : ℚ)^20 ≤ 2^a := pow_le_pow_right₀ (by norm_num) (by omega)
  have pow11 : (11 : ℚ)^6 ≤ 11^e := pow_le_pow_right₀ (by norm_num) (by omega)
  have s2 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow2) 1
  have s11 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow11) 1
  have nn : (0 : ℚ) ≤ ∏ p ∈ P \ core, (1+1/(p:ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
  have final := mul_le_mul (mul_le_mul s2 s11 (by positivity) (by positivity)) weight nn (by positivity)
  rw [eq] at final
  exact (not_lt_of_ge final) (by decide +kernel)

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

private abbrev sevens : Finset ℕ := {223,307,601,853}

/-- The case with an identified supplier of seven. A supplier of 61
also excludes the exponent class two modulo four. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 194 ≤ e → (e%4=2 ∨ 8192 ∣ e) →
    64 ≤ a → a%4=2 → (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    (∀ r ∈ P, r % 4 = 3 → ∃! q, q ∈ P ∧ 2*r ≤ q+1 ∧ r ∣ q+1) → (∃ s ∈ ({223,307,601,853} : Finset ℕ), s ∈ P ∧ ∀ q ∈ P, 7 ∣ q+1 → q=s) →
    ((487 ∈ P ∨ 853 ∈ P) → 8192 ∣ e) →
    (∏ p ∈ P, p) ≤ D * (2*(∏ p ∈ P, p) - ∏ p ∈ P, (p+1))

/-- With all four candidate suppliers of seven absent, the support must
contain 487 or 967, and each of these must itself have a larger supplier. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ (a e : ℕ) (P : Finset ℕ), 194 ≤ e → (e%4=2 ∨ 8192 ∣ e) →
    64 ≤ a → a%4=2 → (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    (∀ r ∈ P, r % 4 = 3 → ∃! q, q ∈ P ∧ 2*r ≤ q+1 ∧ r ∣ q+1) → (∀ s ∈ ({223,307,601,853} : Finset ℕ), s ∉ P) →
    (487 ∈ P ∨ 967 ∈ P) → (487 ∈ P → 8192 ∣ e) →
    (∏ p ∈ P, p) ≤ D * (2*(∏ p ∈ P, p) - ∏ p ∈ P, (p+1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨D1,h1⟩ ⟨D2,h2⟩
  refine ⟨max D1 D2,?_⟩
  intro a e P he cls ha ha4 hP zP incl excl E
  have ea : Even a := Nat.even_iff.mpr (by omega)
  have ee : Even e := Nat.even_iff.mpr (by rcases cls with m | ⟨k,hk⟩ <;> omega)
  have link := linked_of_balance ea ee hP zP E
  have f := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  have exp61 (hit : 487 ∈ P ∨ 853 ∈ P) : 8192 ∣ e := by
    rcases cls with c | d
    · have hd : 61 ∣ 1+11^e := (by decide : 61 ∣ 1+11^2).trans
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (e0 := 2) c)
      have no := f.2.2.2.2.2.2.2 61 (by decide) (by decide) (by decide) hd
      rcases hit with h | h
      · exact False.elim (no 487 h (by decide))
      · exact False.elim (no 853 h (by decide))
    · exact d
  by_cases known : ∃ s ∈ sevens, s ∈ P
  · obtain ⟨s,hs,sp⟩ := known
    have dv := (by decide : ∀ s ∈ sevens, 7 ∣ s+1) s hs
    apply (h1 a e P he cls ha ha4 hP zP incl excl E link ⟨s,hs,sp,?_⟩ exp61).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))
    intro q hq dq
    exact f.2.2.1 7 (by decide) (by decide) (by decide) q hq s sp dq dv
  · push Not at known
    obtain ⟨p,hp,inp⟩ := forced_prime ha ha4 he hP incl excl E
    have rest := (by decide : ∀ p ∈ hits, p ∈ sevens ∨ p=487 ∨ p=967) p hp
    have either : 487 ∈ P ∨ 967 ∈ P := by
      rcases rest with hs | rfl | rfl
      · exact (known p hs inp).elim
      · exact Or.inl inp
      · exact Or.inr inp
    exact (h2 a e P he cls ha ha4 hP zP incl excl E link known either (fun h => exp61 (Or.inl h))).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
