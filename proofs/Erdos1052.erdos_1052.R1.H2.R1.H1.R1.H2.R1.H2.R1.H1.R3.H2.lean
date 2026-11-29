import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3

/-! The 3-divisible, 9-free exponent branch for the repeated odd component 625.
The forced prime 13 consumes its own seed valuation. Its successor forces 7.
The search starts with both primes. The binary component has already supplied
13, so 13 is excluded from both the successor candidates and the tail budget.
The divisibility, tail estimates and finite-search soundness adapt @Dolcruz's
PR 45761. The factor witnesses and complete subtree certificates are recalculated
for the five-prime starting set. The 534 subtree certificates cover 18,697 search states.

The window, divisibility, and path-tail lemmas below adapt the public proof by
@aroth01 (lefttosolve2/open-math-agents PR 35099) from odd core 25 to 625.
The underlying path and factor lemmas are those of @adammcarter.
-/
namespace Seed13Certificate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 13 && c != 313 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 625 * X.prod ≤ 626 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 4 == 0 then 0 else
  if (5 ^ 2 * succProd X) % 5 ^ 4 == 0 then 1 else
  if (5 ^ 3 * succProd X) % 5 ^ 4 == 0 then 2 else 3

/-- Least possible Mersenne prime at or above N, up to the end of the finite sieve. -/
def mersenneStart (N : ℕ) :=
  if N≤3 then 3 else
  if N≤7 then 7 else
  if N≤31 then 31 else
  if N≤127 then 127 else
  if N≤8191 then 8191 else
  if N≤131071 then 131071 else
  if N≤524287 then 524287 else
  if N≤2147483647 then 2147483647 else
  if N≤2305843009213693951 then 2305843009213693951 else
  N

theorem start_ge (N : ℕ) : N ≤ mersenneStart N := by
  unfold mersenneStart
  split_ifs <;> omega

set_option maxHeartbeats 3000000 in
theorem start_le {N q k : ℕ} (lb : N≤q) (prime : q.Prime) (eq : q+1=2^k) : mersenneStart N ≤ q := by
  by_cases large : 61≤k
  · have big := Nat.pow_le_pow_right (by decide : 0<2) large
    change 2305843009213693952≤2^k at big
    unfold mersenneStart
    split_ifs <;> omega
  have tab : ∀ i : Fin 61, i.val≤1 ∨ i.val∈([2, 3, 5, 7, 13, 17, 19, 31]:List ℕ) ∨
      ∃ d∈([3, 7, 23, 31, 47, 127, 223, 233, 431, 2351, 6361, 13367, 179951]:List ℕ), 1<d ∧ d<2^i.val-1 ∧ d∣2^i.val-1 := by decide
  rcases tab ⟨k,by omega⟩ with small|yes|⟨d,_,one,lt,dv⟩
  · change k≤1 at small
    have h := prime.two_le
    interval_cases k <;> norm_num at eq <;> omega
  · change k∈([2, 3, 5, 7, 13, 17, 19, 31]:List ℕ) at yes
    simp at yes
    rcases yes with h|h|h|h|h|h|h|h <;> subst k <;> norm_num at eq <;>
      unfold mersenneStart <;> split_ifs <;> omega
  · change d<2^k-1 at lt
    change d∣2^k-1 at dv
    have en : 2^k-1=q := by omega
    rw [en] at lt dv
    rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 626 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X) * (mersenneStart N+1) <
      2 * 2 ^ 128 * 625 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (mersenneStart N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  closed13 : ∀ p ∈ P, (p+1)%13 ≠ 0
  hc313 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h313 : c ≠ 313) (h13 : c ≠ 13)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨h13,h313⟩, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 4 ∣ 5 ^ a * s) : 5 ^ 4 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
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

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N F E : ℕ} (hN : 5≤N) (hF : 5≤F) (hPi : 0<Pi)
    (h : (2^128+1)*626*S*(N+1)^E*(F+1) < 2*2^128*625*Pi*(N-1)^E*(F-3)) :
    (1+1/(2:ℚ)^128)*(626/625)*((S:ℚ)/Pi)*(((N:ℚ)+1)/((N:ℚ)-1))^E*
      (((F:ℚ)+1)/((F:ℚ)-3)) < 2 := by
  have n1 : 1≤N := by omega
  have f3 : 3≤F := by omega
  have nbig : (1:ℚ)<N := by exact_mod_cast (by omega : 1<N)
  have fbig : (3:ℚ)<F := by exact_mod_cast (by omega : 3<F)
  have pp : (0:ℚ)<Pi := by exact_mod_cast hPi
  have cast := (Nat.cast_lt (α:=ℚ)).mpr h
  push_cast [Nat.cast_sub n1,Nat.cast_sub f3] at cast
  have eq : (1+1/(2:ℚ)^128)*(626/625)*((S:ℚ)/Pi)*(((N:ℚ)+1)/((N:ℚ)-1))^E*(((F:ℚ)+1)/((F:ℚ)-3)) =
      ((2^128+1)*626*S*((N:ℚ)+1)^E*((F:ℚ)+1))/(2^128*625*Pi*((N:ℚ)-1)^E*((F:ℚ)-3)) := by
    rw [div_pow]
    field_simp
  rw [eq,div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc313 q hqP (e ▸ (hg q).1))
      (fun e => C.closed13 q hqP (Nat.mod_eq_zero_of_dvd (e ▸ (hg q).1)))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 4 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3) := by
    refine tail_bound _ _ (mersenneStart N) rfl (by have := start_ge N; omega)
      (fun q hq => by
        obtain ⟨k,hk⟩ := hpow q hq
        have qr := hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact start_le (hQN q qr) (C.hP q (hQP q qr)).1 hk)
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ mersenneStart N := by exact_mod_cast hN5.trans (start_ge N)
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 (hN5.trans (start_ge N)) hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((mersenneStart N : ℚ) + 1) / ((mersenneStart N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


end Seed13Certificate

namespace Seed13Certificate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

theorem least_shape {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {p : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hp : p ∈ P) (hpX : p ∉ X)
    (hmin : ∀ c ∈ P, c < p → c ∈ X) :
    ∃ d ∈ subProds (opens X), ∃ j < 4, ¬ 5 ^ 4 ∣ 5 ^ j * succProd X ∧
      ∃ i, 1 ≤ i ∧ p + 1 = 2 ^ i * (5 ^ j * d) := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hmin c hcP (by have := hc.two_le; omega)
    refine mem_opens hcX (fun e => C.hc313 p hp (e ▸ hcp))
      (fun e => C.closed13 p hp (Nat.mod_eq_zero_of_dvd (e ▸ hcp))) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 4 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 4 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  refine ⟨d, hmem, j, hjL, ?_, i, hi1, hpw⟩
  intro hbad
  have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
  have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
    (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
  rw [Finset.prod_singleton] at h4
  exact C.led (hbad.trans (h3.trans h4))

/-- A divisor suggested by the certificate can only remove a composite. -/
def composite (f : ℕ → ℕ) (p : ℕ) : Bool :=
  let d := f p
  decide (1 < d ∧ d < p ∧ p % d = 0)

theorem prime_passes {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) : composite f p = false := by
  simp only [composite, decide_eq_false_iff_not]
  rintro ⟨h1, h2, h3⟩
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

def powerCandidates (w N B : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let hi := (B / w).log2 + 1
  (List.range (hi - lo)).map fun k => 2 ^ (lo + k) * w - 1

theorem mem_powerCandidates {w N B i p : ℕ} (hw : 0 < w) (hi : 1 ≤ i)
    (hN : N ≤ p) (hB : p < B) (h : p + 1 = 2 ^ i * w) : p ∈ powerCandidates w N B := by
  have hlo : (N / w).log2 + 1 ≤ i := by
    by_cases hz : N / w = 0
    · simp [hz, hi]
    · have hh : N / w < 2 ^ i := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
      have hlog := (Nat.log2_lt hz).mpr hh
      omega
  have hhi : i ≤ (B / w).log2 := by
    have hh : 2 ^ i ≤ B / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
    exact (Nat.le_log2 (by have := Nat.one_le_two_pow (n := i); omega)).mpr hh
  apply List.mem_map.mpr
  refine ⟨i - ((N / w).log2 + 1), List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.add_sub_of_le hlo]
  omega

end Seed13Certificate

/-! Soundness of a bounded-height certificate with unbounded prime tails. -/

namespace Seed13Certificate

def jump (X : List ℕ) (N : ℕ) : ℕ :=
  let a := 626 * succProd X
  max N (a / (1250 * X.prod - a) + 1)

theorem jump_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N : ℕ}
    (h : St P X [] N) : St P X [] (jump X N) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hlt => ?_⟩
  by_contra hpX
  have hn : N ≤ p := by by_contra! he; exact hpX (h.2.2.2 p hp he)
  have hu : ¬ upOk (p :: X) = true := fun he => up_kill C (incl h hp hpX) he
  simp only [upOk, decide_eq_true_eq, not_le, succProd, List.map_cons, List.prod_cons] at hu
  let a := 626 * succProd X
  let b := 1250 * X.prod
  have hb : a * (p + 1) < b * p := by
    dsimp [a, b, succProd]
    nlinarith only [hu]
  have hab : a ≤ b := by
    by_contra! he
    have := Nat.mul_le_mul_right p he.le
    nlinarith
  have he := Nat.sub_add_cancel hab
  have hprod := congrArg (· * p) he
  have hq : a < p * (b - a) := by nlinarith only [hb, hprod]
  have hb0 : 0 < b - a := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hq
  have hltp := (Nat.div_lt_iff_lt_mul hb0).mpr hq
  change p < max N (a / (b - a) + 1) at hlt
  omega

def cutoff (X : List ℕ) (N : ℕ) : ℕ :=
  let target := 2 ^ 128 * 1250 * X.prod
  let current := (2 ^ 128 + 1) * 626 * succProd X
  let t := (opens X).length + ledgerLeft X
  max 5 (max N ((2 * t + 4) * target / (target - current) + 1))

end Seed13Certificate

/-! Divisor witnesses for the least-prime calculation. The soundness check
verifies each returned divisor and does not assume that this table is complete. -/
namespace Seed13Certificate

def chooseDivisor (n product : ℕ) (alternatives : List ℕ) : ℕ :=
  let d := n.gcd product
  if d < n then d else (alternatives.find? (fun t => t < n && n % t == 0)).getD 1

def suggestedDivisor (n : ℕ) : ℕ :=
  if n % 3 = 0 then 3 else
  if n % 5 = 0 then 5 else
  if n % 7 = 0 then 7 else
  if n % 11 = 0 then 11 else
  if n % 17 = 0 then 17 else
  if n % 19 = 0 then 19 else
  if n % 23 = 0 then 23 else
  if n % 29 = 0 then 29 else
  if n % 31 = 0 then 31 else
  let key := n%127
  (if key < 63 then (if key < 31 then (if key < 15 then (if key < 7 then (if key < 3 then (if key < 1 then chooseDivisor n 1025169781 [41, 47, 59, 71, 127] else (if key < 2 then chooseDivisor n 50514042977826006195385217 [53, 173, 233, 283, 293, 347, 367, 431, 941, 5521] else chooseDivisor n 67112934552319643 [13, 37, 53, 67, 191, 359, 683, 839])) else (if key < 5 then (if key < 4 then chooseDivisor n 47246138631219048481996477 [13, 47, 67, 223, 313, 593, 643, 1667, 2053, 12671] else chooseDivisor n 887249014717 [13, 47, 89, 907, 17989]) else (if key < 6 then chooseDivisor n 12799323117774223199143 [13, 37, 41, 59, 67, 71, 139, 349, 4271, 11161] else chooseDivisor n 676133 [71, 89, 107]))) else (if key < 11 then (if key < 9 then (if key < 8 then chooseDivisor n 1308766803553215119 [61, 67, 71, 73, 101, 157, 1433, 2719] else chooseDivisor n 103727 [13, 79, 101]) else (if key < 10 then chooseDivisor n 37827823189 [13, 53, 61, 479, 1879] else chooseDivisor n 4388056361617 [47, 71, 109, 139, 229, 379])) else (if key < 13 then (if key < 12 then chooseDivisor n 137200567994552621 [13, 37, 43, 61, 1321, 7817, 10531] else chooseDivisor n 342191382916136588951707047587 [13, 37, 43, 53, 61, 311, 313, 353, 2473, 3733, 3907, 4129]) else (if key < 14 then chooseDivisor n 43819006696072737840191 [13, 37, 41, 53, 79, 101, 439, 811, 1597, 9241] else chooseDivisor n 90675247 [13, 89, 109, 719])))) else (if key < 23 then (if key < 19 then (if key < 17 then (if key < 16 then chooseDivisor n 1210973573700310811 [53, 61, 71, 89, 151, 281, 1171, 1193] else chooseDivisor n 12036425741401 [43, 151, 347, 739, 7229]) else (if key < 18 then chooseDivisor n 11459747 [13, 59, 67, 223] else chooseDivisor n 43073329 [13, 41, 211, 383])) else (if key < 21 then (if key < 20 then chooseDivisor n 2347934969189207203 [13, 71, 137, 479, 701, 3779, 14633] else chooseDivisor n 13939 [53, 263]) else (if key < 22 then chooseDivisor n 17609875907 [13, 59, 101, 103, 2207] else chooseDivisor n 72272352020361181 [13, 37, 41, 257, 1447, 2683, 3673]))) else (if key < 27 then (if key < 25 then (if key < 24 then chooseDivisor n 75688855979726141 [41, 43, 47, 151, 229, 4987, 5297] else chooseDivisor n 2409888857 [41, 47, 641, 1951]) else (if key < 26 then chooseDivisor n 10863581941391803 [13, 37, 59, 101, 103, 109, 439, 769] else chooseDivisor n 285680161 [13, 67, 431, 761])) else (if key < 29 then (if key < 28 then chooseDivisor n 748295338235329 [83, 89, 2153, 3931, 11969] else chooseDivisor n 2499422588143 [13, 43, 73, 223, 349, 787]) else (if key < 30 then chooseDivisor n 4187491590097777 [13, 37, 41, 61, 353, 2371, 4159] else chooseDivisor n 72917 [13, 71, 79]))))) else (if key < 47 then (if key < 39 then (if key < 35 then (if key < 33 then (if key < 32 then chooseDivisor n 889442650002825626773 [13, 71, 179, 347, 1039, 1873, 2351, 3391] else chooseDivisor n 199908350273 [107, 193, 1663, 5821]) else (if key < 34 then chooseDivisor n 1347193690693 [37, 53, 101, 131, 137, 379] else chooseDivisor n 159805381991496817515656722811 [13, 41, 47, 79, 89, 193, 467, 499, 997, 1187, 3907, 4363])) else (if key < 37 then (if key < 36 then chooseDivisor n 10067215038783487 [13, 43, 79, 1789, 6451, 19753] else chooseDivisor n 52988755479881 [13, 41, 43, 59, 61, 569, 1129]) else (if key < 38 then chooseDivisor n 10306907 [13, 769, 1031] else chooseDivisor n 5676485981873447 [13, 61, 113, 211, 281, 347, 3079]))) else (if key < 43 then (if key < 41 then (if key < 40 then chooseDivisor n 23574707 [13, 43, 181, 233] else chooseDivisor n 900896332330936013 [41, 47, 61, 79, 193, 311, 467, 3461]) else (if key < 42 then chooseDivisor n 7955979239 [13, 43, 157, 269, 337] else chooseDivisor n 84974366526751 [13, 37, 53, 97, 101, 313, 1087])) else (if key < 45 then (if key < 44 then chooseDivisor n 7185071594779 [13, 163, 1103, 1373, 2239] else chooseDivisor n 4343728469873 [13, 53, 101, 139, 167, 2689]) else (if key < 46 then chooseDivisor n 7939526933 [13, 37, 71, 83, 2801] else chooseDivisor n 71599121786569 [13, 37, 47, 109, 167, 257, 677])))) else (if key < 55 then (if key < 51 then (if key < 49 then (if key < 48 then chooseDivisor n 12897079 [13, 71, 89, 157] else chooseDivisor n 102453438759061 [13, 37, 109, 419, 743, 6277]) else (if key < 50 then chooseDivisor n 6903704778520493 [37, 83, 167, 239, 263, 331, 647] else chooseDivisor n 39156472783916034469 [13, 59, 433, 953, 2687, 3187, 14447])) else (if key < 53 then (if key < 52 then chooseDivisor n 31512791439694100398683829 [37, 41, 43, 47, 157, 191, 211, 233, 1021, 2341, 2917] else chooseDivisor n 2237927423 [83, 1871, 14411]) else (if key < 54 then chooseDivisor n 23718924252326359667 [13, 47, 59, 61, 227, 661, 4943, 14543] else chooseDivisor n 74175208697887349 [13, 41, 67, 71, 137, 367, 401, 1451]))) else (if key < 59 then (if key < 57 then (if key < 56 then chooseDivisor n 46691047 [13, 61, 97, 607] else chooseDivisor n 7548298410005373397 [13, 73, 263, 271, 967, 6199, 18617]) else (if key < 58 then chooseDivisor n 481098924476824866277 [13, 41, 43, 47, 83, 181, 193, 239, 577, 1117] else chooseDivisor n 197827747 [13, 41, 47, 53, 149])) else (if key < 61 then (if key < 60 then chooseDivisor n 454397963291257399231 [61, 113, 139, 167, 523, 743, 1459, 5009] else chooseDivisor n 1014616178992038233 [13, 37, 241, 271, 311, 383, 397, 683]) else (if key < 62 then chooseDivisor n 170357530381811135622965173 [13, 37, 41, 47, 83, 137, 139, 191, 227, 313, 2131, 4021] else chooseDivisor n 23969781809521649 [67, 103, 317, 347, 3259, 9689])))))) else (if key < 95 then (if key < 79 then (if key < 71 then (if key < 67 then (if key < 65 then (if key < 64 then chooseDivisor n 26103516331045751 [13, 53, 181, 1789, 8753, 13367] else chooseDivisor n 52193947 [13, 997, 4027]) else (if key < 66 then chooseDivisor n 8293378154934533 [41, 61, 79, 83, 181, 601, 4649] else chooseDivisor n 12901729400619841279511 [13, 37, 41, 53, 71, 97, 157, 307, 4159, 8941])) else (if key < 69 then (if key < 68 then chooseDivisor n 40468640716393 [37, 41, 43, 61, 103, 293, 337] else chooseDivisor n 537862559 [13, 41, 61, 71, 233]) else (if key < 70 then chooseDivisor n 2390075969047359481837 [13, 43, 53, 103, 139, 293, 743, 3767, 6871] else chooseDivisor n 10935424304810264053456259 [13, 37, 41, 59, 61, 79, 163, 563, 757, 4507, 6229]))) else (if key < 75 then (if key < 73 then (if key < 72 then chooseDivisor n 159075260305777829 [13, 37, 43, 53, 101, 331, 1483, 2927] else chooseDivisor n 409095734260864547 [13, 41, 59, 67, 149, 317, 1553, 2647]) else (if key < 74 then chooseDivisor n 535670759188263403 [89, 151, 1009, 2161, 3251, 5623] else chooseDivisor n 148507853 [13, 43, 149, 1783])) else (if key < 77 then (if key < 76 then chooseDivisor n 209675581659583 [13, 41, 71, 263, 1193, 17659] else chooseDivisor n 71044206793254825323 [37, 43, 151, 163, 347, 449, 1249, 9323]) else (if key < 78 then chooseDivisor n 9853585627189993 [13, 37, 47, 53, 83, 103, 373, 2579] else chooseDivisor n 9210834027359571139 [13, 47, 59, 67, 97, 257, 367, 523, 797])))) else (if key < 87 then (if key < 83 then (if key < 81 then (if key < 80 then chooseDivisor n 1013641603 [13, 37, 857, 2459] else chooseDivisor n 1267083350100808532643899004955979 [13, 41, 61, 83, 97, 523, 991, 3919, 4111, 5323, 7823, 13921]) else (if key < 82 then chooseDivisor n 228463095757 [13, 47, 211, 859, 2063] else chooseDivisor n 1745505166376698051 [13, 43, 53, 83, 113, 1259, 2039, 2447])) else (if key < 85 then (if key < 84 then chooseDivisor n 1 [] else chooseDivisor n 797087936011 [41, 79, 157, 367, 4271]) else (if key < 86 then chooseDivisor n 5763942107365513174092821 [13, 59, 79, 397, 421, 457, 619, 1033, 1289, 1511] else chooseDivisor n 26300304184448489 [13, 73, 173, 241, 439, 1021, 1483]))) else (if key < 91 then (if key < 89 then (if key < 88 then chooseDivisor n 18469301 [59, 71, 4409] else chooseDivisor n 133758974281 [37, 47, 59, 83, 113, 139]) else (if key < 90 then chooseDivisor n 61069 [173, 353] else chooseDivisor n 24671290033 [13, 43, 137, 277, 1163])) else (if key < 93 then (if key < 92 then chooseDivisor n 202917384707569679797 [13, 37, 41, 47, 197, 239, 1051, 1423, 3109] else chooseDivisor n 112307 [13, 53, 163]) else (if key < 94 then chooseDivisor n 1790147945907703 [47, 149, 193, 197, 1013, 6637] else chooseDivisor n 1747186879023015698398840333 [13, 41, 43, 61, 113, 151, 277, 1171, 1291, 11987, 14591]))))) else (if key < 111 then (if key < 103 then (if key < 99 then (if key < 97 then (if key < 96 then chooseDivisor n 51555164980943 [13, 593, 1303, 1447, 3547] else chooseDivisor n 103917225470151739061853581 [41, 59, 61, 67, 83, 149, 167, 433, 449, 1327, 19727]) else (if key < 98 then chooseDivisor n 835248246292027 [41, 59, 107, 487, 1031, 6427] else chooseDivisor n 7134569 [13, 79, 6947])) else (if key < 101 then (if key < 100 then chooseDivisor n 263204569 [37, 61, 277, 421] else chooseDivisor n 1190197733 [41, 53, 421, 1301]) else (if key < 102 then chooseDivisor n 597567841564369 [13, 41, 59, 293, 313, 383, 541] else chooseDivisor n 1284984542893131392663 [13, 41, 47, 59, 83, 197, 239, 449, 467, 1061]))) else (if key < 107 then (if key < 105 then (if key < 104 then chooseDivisor n 119244598901313529041329737 [13, 37, 67, 79, 101, 163, 211, 239, 1553, 3541, 10259] else chooseDivisor n 1809663218050859249 [13, 37, 43, 47, 53, 59, 73, 107, 199, 383]) else (if key < 106 then chooseDivisor n 44773726215907 [13, 41, 83, 107, 1307, 7237] else chooseDivisor n 54395546970315421 [13, 37, 101, 139, 223, 2017, 17909])) else (if key < 109 then (if key < 108 then chooseDivisor n 4202636810325187 [13, 53, 59, 61, 311, 317, 17191] else chooseDivisor n 38541774558618007973413 [13, 37, 47, 53, 59, 67, 71, 73, 317, 953, 5197]) else (if key < 110 then chooseDivisor n 30334269208589 [113, 199, 223, 761, 7949] else chooseDivisor n 4640077628303 [13, 251, 317, 619, 7247])))) else (if key < 119 then (if key < 115 then (if key < 113 then (if key < 112 then chooseDivisor n 246891047 [13, 37, 47, 67, 163] else chooseDivisor n 90479 [173, 523]) else (if key < 114 then chooseDivisor n 132952615236731 [41, 53, 67, 103, 149, 157, 379] else chooseDivisor n 972542335267028721424633 [37, 41, 61, 67, 79, 83, 89, 163, 191, 683, 12641])) else (if key < 117 then (if key < 116 then chooseDivisor n 3529350298371567355280005567 [13, 47, 53, 67, 233, 283, 353, 587, 2333, 3271, 15601] else chooseDivisor n 51801999201961439 [53, 61, 101, 163, 347, 809, 3467]) else (if key < 118 then chooseDivisor n 108650380021044924907 [13, 37, 67, 89, 131, 151, 179, 1187, 9013] else chooseDivisor n 15192119125492034408393738085401359607757361 [13, 41, 47, 59, 67, 73, 83, 113, 139, 181, 193, 211, 659, 1531, 1583, 3209, 5261, 8111]))) else (if key < 123 then (if key < 121 then (if key < 120 then chooseDivisor n 149008420705583 [59, 79, 107, 167, 541, 3307] else chooseDivisor n 84524217093492558662839 [13, 41, 53, 107, 317, 587, 1567, 7151, 13411]) else (if key < 122 then chooseDivisor n 64742741176982948417 [13, 37, 103, 113, 991, 1013, 1213, 9497] else chooseDivisor n 3015206784490261290007 [13, 41, 43, 109, 181, 587, 823, 3079, 4483])) else (if key < 125 then (if key < 124 then chooseDivisor n 49640888241470742749 [13, 59, 347, 827, 5059, 5879, 7583] else chooseDivisor n 12011260078836292109222736841656206437745857 [13, 41, 47, 53, 107, 139, 173, 179, 233, 421, 547, 821, 839, 2503, 2609, 4283, 19001]) else (if key < 126 then chooseDivisor n 84412556651799842842998562482085063 [13, 41, 67, 79, 101, 107, 139, 163, 181, 191, 241, 599, 1259, 1381, 14083] else chooseDivisor n 179095069566836088260673417912773077194706030024824635808978812598866739818521445097457063496302271381916986376775427466002218926883615163289750102406292441135270885651441807989439733089222980093584985227056429837715538062708693594985842187 [13, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 107, 109, 113, 131, 137, 149, 151, 157, 167, 181, 193, 197, 223, 233, 241, 251, 257, 277, 311, 313, 331, 337, 347, 349, 353, 367, 373, 383, 389, 419, 431, 487, 523, 569, 571, 613, 619, 647, 677, 701, 773, 857, 877, 883, 887, 991, 1109, 1193, 1217, 1453, 1483, 1489, 1549, 1637, 1699, 2089, 2203, 2267, 2729, 2731, 2819, 2833, 2917, 3079, 3931, 4093, 4253, 4421, 5147, 5399, 6079, 6899, 11783, 11959])))))))

end Seed13Certificate

/-! A search state retains the prime-product and the list of unused factors. -/

namespace Seed13Certificate

def downward (X : List ℕ) : Prop :=
  ∀ x ∈ X, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ x + 1 → c ∈ X

theorem down_cons {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {p : ℕ}
    (hx : downward X) (hp : p ∈ P) (hmin : ∀ q ∈ P, q < p → q ∈ X) : downward (p :: X) := by
  intro x hxm c hc hc2 hc5 hd
  rw [List.mem_cons] at hxm
  apply List.mem_cons_of_mem
  rcases hxm with rfl | hg
  · have hcP := C.s1 c hc hc2 hc5 x hp hd
    have hcp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hc hc2
      (C.hP x hp).1 (C.hP x hp).2 hd
    exact hmin c hcP (by have := hc.two_le; omega)
  · exact hx x hg c hc hc2 hc5 hd

theorem opens_cons {X : List ℕ} {p : ℕ}
    (hdown : downward X) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hpin : p ∉ X) (h313 : 313 ∈ X) (h13 : 13 ∈ X) :
    opens (p :: X) = p :: (opens X).filter (fun c => (p + 1) % c != 0) := by
  have hp13 : p ≠ 13 := fun e => hpin (e.symm ▸ h13)
  have hp313 : p ≠ 313 := fun e => hpin (e.symm ▸ h313)
  have hself : (p + 1) % p ≠ 0 := by
    rw [Nat.add_mod_left]
    have := hp.two_le
    simpa [Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hrest : X.all (fun x => (x + 1) % p != 0) = true := by
    rw [List.all_eq_true]
    intro x hx
    exact bne_iff_ne.mpr fun he => hpin (hdown x hx p hp hp2 hp5 (Nat.dvd_of_mod_eq_zero he))
  simp [opens, List.filter_filter, hp13, hp313, hself, hrest, hp.ne_one,
    Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

structure Totals where
  num : ℕ
  den : ℕ
  free : List ℕ

def totals (X : List ℕ) : Totals := ⟨succProd X, X.prod, opens X⟩

def Totals.add (r : Totals) (p : ℕ) : Totals :=
  ⟨(p + 1) * r.num, p * r.den, p :: r.free.filter (fun c => (p + 1) % c != 0)⟩

def Totals.ledger (r : Totals) : ℕ :=
  if (5 * r.num) % 625 == 0 then 0 else
  if (25 * r.num) % 625 == 0 then 1 else
  if (125 * r.num) % 625 == 0 then 2 else 3

def tooLarge (r : Totals) : Bool := 1250 * r.den ≤ 626 * r.num

def smallTail (r : Totals) (t n : ℕ) : Bool :=
  5 ≤ n && ((2^128+1) * 626 * r.num) * (n+1)^t*(mersenneStart n+1)
    < (2^128 * 1250 * r.den) * (n-1)^t * (mersenneStart n-3)

def nextThreshold (r : Totals) (N : ℕ) : ℕ :=
  max N (626 * r.num / (1250 * r.den - 626 * r.num) + 1)

def lastThreshold (r : Totals) (t N : ℕ) : ℕ :=
  let a := 2^128 * 1250 * r.den
  max 5 (max N ((2*t+4) * a / (a - (2^128+1)*626*r.num) + 1))

theorem smallTail_eq (X : List ℕ) (n : ℕ) :
    smallTail (totals X) ((totals X).free.length + (totals X).ledger) n = lowOk X n := by
  simp only [lowOk, smallTail, totals, Totals.ledger, ledgerLeft]
  rfl

theorem tooLarge_eq (X : List ℕ) : tooLarge (totals X) = upOk X := rfl
theorem nextThreshold_eq (X : List ℕ) (N : ℕ) : nextThreshold (totals X) N = jump X N := rfl

theorem lastThreshold_eq (X : List ℕ) (N : ℕ) :
    lastThreshold (totals X) ((totals X).free.length + (totals X).ledger) N = cutoff X N := rfl

theorem totals_cons {X : List ℕ} {p : ℕ} (hdown : downward X)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpin : p ∉ X) (h313 : 313 ∈ X) (h13 : 13 ∈ X) :
    totals (p :: X) = (totals X).add p := by
  simp [totals, Totals.add, List.prod_cons, succProd, opens_cons hdown hp hp2 hp5 hpin h313 h13]

def possibilities (r : Totals) (N B : ℕ) : List ℕ :=
  (subProds r.free).flatMap fun d =>
    if 2 * d > B then [] else
    (List.range (r.ledger + 1)).flatMap fun j =>
      (powerCandidates (5 ^ j * d) N B).filter fun p =>
        decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313 ∧ p ≠ 7 ∧ p ≠ 13 ∧ (p+1)%13 ≠ 0) &&
          !composite suggestedDivisor p

theorem least_mem_possibilities {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N B p : ℕ}
    (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hp : p ∈ P) (hpX : p ∉ X)
    (hmin : ∀ c ∈ P, c < p → c ∈ X) (hN : N ≤ p) (hB : p < B) (hp5 : p ≠ 5)
    (hc : 79 ∈ X ∧ 157 ∈ X ∧ 313 ∈ X ∧ 7 ∈ X ∧ 13 ∈ X) :
    p ∈ possibilities (totals X) N B := by
  obtain ⟨d, hd, j, hj, hledger, i, hi, h⟩ := least_shape C hXP hXn hp hpX hmin
  have hj' : j ≤ (totals X).ledger := by
    change j ≤ ledgerLeft X
    unfold ledgerLeft
    split_ifs with h1 h2 h3
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 1 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)))
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 2 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)))
    · by_contra! hbad
      exact hledger (pow_mul_dvd (by omega : 3 ≤ j) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)))
    · omega
  have hdB : ¬ 2 * d > B := by
    have hi2 := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    have hj1 : 1 ≤ 5 ^ j := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul hi2 (Nat.le_mul_of_pos_left d (by omega : 0 < 5 ^ j))
    omega
  have hn79 : p ≠ 79 := fun e => hpX (e.symm ▸ hc.1)
  have hn157 : p ≠ 157 := fun e => hpX (e.symm ▸ hc.2.1)
  have hn313 : p ≠ 313 := fun e => hpX (e.symm ▸ hc.2.2.1)
  apply List.mem_flatMap.mpr
  refine ⟨d, hd, ?_⟩
  simp only [hdB, if_false]
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    prime_passes (C.hP p hp).1, and_true]
  exact ⟨mem_powerCandidates (by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h; omega)
    hi hN hB h, hN, hB, hp5, hn79, hn157, hn313, fun e => hpX (e.symm ▸ hc.2.2.2.1), fun e => hpX (e.symm ▸ hc.2.2.2.2), C.closed13 _ hp⟩

def fastAudit : ℕ → Totals → ℕ → Bool
  | 0, r, N => tooLarge r || smallTail r (r.free.length + r.ledger) N
  | k + 1, r, N =>
    let t := r.free.length + r.ledger
    let J := nextThreshold r N
    let B := lastThreshold r t J
    tooLarge r || smallTail r t J ||
      (smallTail r t B && (possibilities r J B).all
        (fun p => smallTail r t p || fastAudit k (r.add p) (p + 1)))

theorem fast_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (h5 : 5 ∉ P) :
    ∀ k X N, fastAudit k (totals X) N = true → St P X [] N → downward X →
      (79 ∈ X ∧ 157 ∈ X ∧ 313 ∈ X ∧ 7 ∈ X ∧ 13 ∈ X) → False
  | 0, X, N, hg, h, _, _ => by
    simp only [fastAudit, tooLarge_eq, smallTail_eq, nextThreshold_eq, lastThreshold_eq, Bool.or_eq_true] at hg
    rcases hg with hu | hl
    · exact up_kill C h hu
    · exact low_kill C h hl
  | k + 1, X, N, hg, h, hw, hbase => by
    simp only [fastAudit, tooLarge_eq, smallTail_eq, nextThreshold_eq, lastThreshold_eq, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hg
    have hj := jump_sound C h
    rcases hg with (hu | hl) | ⟨hcut, hall⟩
    · exact up_kill C h hu
    · exact low_kill C hj hl
    let B := cutoff X (jump X N)
    by_cases hb : ∀ p ∈ P, p < B → p ∈ X
    · exact low_kill C ⟨h.1, h.2.1, h.2.2.1, hb⟩ hcut
    push Not at hb
    obtain ⟨q, hqP, hqB, hqX⟩ := hb
    let Q := P.filter (fun p => p ∉ X)
    have hq : q ∈ Q := Finset.mem_filter.mpr ⟨hqP, hqX⟩
    have hne : Q.Nonempty := ⟨q, hq⟩
    let p := Q.min' hne
    have hpQ : p ∈ Q := Finset.min'_mem Q hne
    obtain ⟨hpP, hpX⟩ := Finset.mem_filter.mp hpQ
    have hmin : ∀ c ∈ P, c < p → c ∈ X := by
      intro c hc hcp
      by_contra hcX
      exact (not_le_of_gt hcp) (Finset.min'_le Q c (Finset.mem_filter.mpr ⟨hc, hcX⟩))
    have hpB : p < B := (Finset.min'_le Q q hq).trans_lt hqB
    have hJ : jump X N ≤ p := by by_contra! hh; exact hpX (hj.2.2.2 p hpP hh)
    have hp5 : p ≠ 5 := fun he => h5 (he ▸ hpP)
    have hpIn := least_mem_possibilities C h.1 h.2.1 hpP hpX hmin hJ hpB hp5 hbase
    have hsp : St P X [] p := ⟨h.1, h.2.1, h.2.2.1, hmin⟩
    rcases hall p hpIn with hl | ht
    · exact low_kill C hsp hl
    · rw [← totals_cons hw (C.hP p hpP).1 (C.hP p hpP).2 hp5 hpX hbase.2.2.1 hbase.2.2.2.2] at ht
      refine fast_sound C h5 k (p :: X) (p + 1) ht ?_ (down_cons C hw hpP hmin) ?_
      swap
      · exact ⟨List.mem_cons_of_mem _ hbase.1, List.mem_cons_of_mem _ hbase.2.1,
          List.mem_cons_of_mem _ hbase.2.2.1, List.mem_cons_of_mem _ hbase.2.2.2.1, List.mem_cons_of_mem _ hbase.2.2.2.2⟩
      have hin := incl hsp hpP hpX
      refine ⟨hin.1, hin.2.1, hin.2.2.1, fun x hx hxp => ?_⟩
      by_cases hxp' : x = p
      · simp [hxp']
      · exact List.mem_cons_of_mem _ (hmin x hx (by omega))

def heavyCases (k : ℕ) (r : Totals) : List ℕ → Prop
  | [] => True
  | p :: ps => fastAudit k (r.add p) (p + 1) = true ∧ heavyCases k r ps

theorem heavy_mem {k : ℕ} {r : Totals} : ∀ {ps : List ℕ}, heavyCases k r ps →
    ∀ p ∈ ps, fastAudit k (r.add p) (p + 1) = true
  | [], _, _, h => (List.not_mem_nil h).elim
  | _ :: _, hs, p, hp => by
    rcases List.mem_cons.mp hp with rfl | h
    · exact hs.1
    · exact heavy_mem hs.2 p h

def cutAudit (k : ℕ) (r : Totals) (N : ℕ) (heavy : List ℕ) : Bool :=
  let t := r.free.length + r.ledger
  let J := nextThreshold r N
  let B := lastThreshold r t J
  tooLarge r || smallTail r t J ||
    (smallTail r t B && (possibilities r J B).all (fun p =>
      smallTail r t p || heavy.contains p || fastAudit k (r.add p) (p + 1)))

theorem combine {k N : ℕ} {r : Totals} {heavy : List ℕ}
    (h : cutAudit k r N heavy = true) (hh : heavyCases k r heavy) :
    fastAudit (k + 1) r N = true := by
  simp only [cutAudit, fastAudit, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
  rcases h with h | ⟨hc, ha⟩
  · exact Or.inl h
  · refine Or.inr ⟨hc, fun p hp => ?_⟩
    rcases ha p hp with (hl | hmem) | hn
    · exact Or.inl hl
    · exact Or.inr (heavy_mem hh p (List.contains_iff_mem.mp hmem))
    · exact Or.inr hn

end Seed13Certificate

-- uses note #204514
namespace Seed13Certificate

def cappedPositiveProducts : List Nat → Nat → List Nat
  | [], B => if B = 0 then [] else [1]
  | c :: xs, B =>
    cappedPositiveProducts xs B ++
      if c > B then []
      else (cappedPositiveProducts xs (B / c)).map (fun d => c * d)

def cappedSubProds (xs : List Nat) (B : Nat) : List Nat :=
  if xs.contains 0 then (subProds xs).filter (fun d => decide (d ≤ B))
  else cappedPositiveProducts xs B

theorem subProd_pos (xs : List Nat) (hx : 0 ∉ xs) : ∀ d ∈ subProds xs, 0 < d := by
  induction xs with
  | nil => simp [subProds]
  | cons c xs ih =>
    have hc0 : c ≠ 0 := fun h => hx (List.mem_cons.mpr (Or.inl h.symm))
    have hc : 0 < c := by omega
    have ht : 0 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    intro d hd
    simp only [subProds, List.mem_append, List.mem_map] at hd
    rcases hd with hd | ⟨k, hk, rfl⟩
    · exact ih ht d hd
    · exact Nat.mul_pos hc (ih ht k hk)

theorem cappedPositiveProducts_eq (xs : List Nat) (B : Nat) (hx : 0 ∉ xs) :
    cappedPositiveProducts xs B = (subProds xs).filter (fun d => decide (d ≤ B)) := by
  induction xs generalizing B with
  | nil => cases B <;> simp [cappedPositiveProducts, subProds]
  | cons c xs ih =>
    have hc0 : c ≠ 0 := fun h => hx (List.mem_cons.mpr (Or.inl h.symm))
    have hc : 0 < c := by omega
    have ht : 0 ∉ xs := fun h => hx (List.mem_cons_of_mem _ h)
    rw [cappedPositiveProducts, subProds, List.filter_append, ih _ ht, List.filter_map]
    by_cases hB : c > B
    · simp only [hB, if_true, List.append_nil, Function.comp_def]
      have hempty : (subProds xs).filter (fun d => decide (c * d ≤ B)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        have hbound := Nat.le_mul_of_pos_right c (subProd_pos xs ht d hd)
        simp [show ¬ c * d ≤ B by omega]
      rw [hempty]
      simp
    · simp only [hB, if_false, ih _ ht, Function.comp_def]
      have hfun : (fun d : Nat => decide (d ≤ B / c)) =
          (fun d : Nat => decide (c * d ≤ B)) := by
        funext d
        simp [Nat.le_div_iff_mul_le hc, Nat.mul_comm d c]
      rw [hfun]

theorem cappedSubProds_eq_filter (xs : List Nat) (B : Nat) :
    cappedSubProds xs B = (subProds xs).filter (fun d => decide (d ≤ B)) := by
  unfold cappedSubProds
  split
  · rfl
  · apply cappedPositiveProducts_eq
    simpa [List.contains_iff_mem] using ‹¬ xs.contains 0 = true›

theorem flatMap_filter_half (xs : List Nat) (B : Nat) (f : Nat → List Nat) :
    (xs.filter (fun d => decide (d ≤ B / 2))).flatMap f =
      xs.flatMap (fun d => if 2 * d > B then [] else f d) := by
  induction xs with
  | nil => rfl
  | cons d xs ih =>
    by_cases hd : d ≤ B / 2
    · have hnot : ¬ 2 * d > B := by omega
      simp [hd, hnot, ih]
    · have hgt : 2 * d > B := by omega
      simp [hd, hgt, ih]

theorem cappedSubProds_flatMap (xs : List Nat) (B : Nat) (f : Nat → List Nat) :
    (cappedSubProds xs (B / 2)).flatMap f =
      (subProds xs).flatMap (fun d => if 2 * d > B then [] else f d) := by
  rw [cappedSubProds_eq_filter, flatMap_filter_half]

end Seed13Certificate

namespace Seed13Certificate

def withNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

theorem withNat_eq {α : Type} (n : Nat) (f : Nat → α) : withNat n f = f n := by
  cases n <;> rfl

def withList {α : Type} : List Nat → (List Nat → α) → α
  | [], f => f []
  | x :: xs, f => withNat x fun y => withList xs fun ys => f (y :: ys)

theorem withList_eq {α : Type} (xs : List Nat) (f : List Nat → α) : withList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [withList, withNat_eq, ih]

def withTotals {α : Type} (r : Totals) (f : Totals → α) : α :=
  withNat r.num fun a => withNat r.den fun b => withList r.free fun xs => f ⟨a,b,xs⟩

theorem withTotals_eq {α : Type} (r : Totals) (f : Totals → α) : withTotals r f = f r := by
  simp only [withTotals, withNat_eq, withList_eq]

def valuePossibilities (r : Totals) (N B : Nat) : List Nat :=
  (cappedSubProds r.free (B / 2)).flatMap fun d =>
    (List.range (r.ledger + 1)).flatMap fun j =>
      (powerCandidates (5 ^ j * d) N B).filter fun p =>
        decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313 ∧ p ≠ 7 ∧ p ≠ 13 ∧ (p+1)%13 ≠ 0) &&
          !composite suggestedDivisor p

theorem valuePossibilities_eq (r : Totals) (N B : Nat) :
    valuePossibilities r N B = possibilities r N B := by
  unfold valuePossibilities possibilities
  rw [cappedSubProds_flatMap]

end Seed13Certificate

namespace Seed13Certificate
def fusedAll (r : Totals) (N B : Nat) (test : Nat → Bool) : Bool :=
  withNat r.ledger fun budget => withNat (B / 2) fun half =>
    (cappedSubProds r.free half).all fun d => withNat d fun d =>
      (List.range (budget+1)).all fun j => withNat (5^j*d) fun w =>
        withNat ((N / w).log2 + 1) fun lo => withNat ((B / w).log2 + 1) fun hi =>
          (List.range (hi-lo)).all fun a => withNat (2^(lo+a)*w-1) fun p =>
            !(decide (N ≤ p ∧ p < B ∧ p ≠ 5 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313 ∧ p ≠ 7 ∧ p ≠ 13 ∧ (p+1)%13 ≠ 0) &&
              !(withNat (suggestedDivisor p) fun v => decide (1 < v ∧ v < p ∧ p % v = 0))) || test p

theorem fusedAll_eq (r : Totals) (N B : Nat) (test : Nat → Bool) :
    fusedAll r N B test = (possibilities r N B).all test := by
  rw [← valuePossibilities_eq]
  simp only [fusedAll, valuePossibilities, powerCandidates, composite, withNat_eq, List.all_flatMap,
    List.all_filter, List.all_map, Function.comp_def]

def fusedFast : Nat → Totals → Nat → Bool
  | 0, r, N => withTotals r fun r => tooLarge r || smallTail r (r.free.length+r.ledger) N
  | k+1, r, N => withTotals r fun r =>
    withNat (r.free.length+r.ledger) fun t => withNat (nextThreshold r N) fun J =>
      tooLarge r || smallTail r t J || (withNat (lastThreshold r t J) fun B =>
        smallTail r t B && fusedAll r J B (fun p => smallTail r t p || fusedFast k (r.add p) (p+1)))

theorem fusedFast_eq (k : Nat) (r : Totals) (N : Nat) : fusedFast k r N = fastAudit k r N := by
  induction k generalizing r N with
  | zero => simp only [fusedFast, withTotals_eq, fastAudit]
  | succ k ih => simp only [fusedFast, withTotals_eq, withNat_eq, fusedAll_eq, ih, fastAudit]

def fusedCut (k : Nat) (r : Totals) (N : Nat) (heavy : List Nat) : Bool :=
  withTotals r fun r => withNat (r.free.length+r.ledger) fun t => withNat (nextThreshold r N) fun J =>
    tooLarge r || smallTail r t J || (withNat (lastThreshold r t J) fun B =>
      smallTail r t B && fusedAll r J B (fun p =>
        smallTail r t p || heavy.contains p || fusedFast k (r.add p) (p+1)))

theorem fusedCut_eq (k : Nat) (r : Totals) (N : Nat) (heavy : List Nat) :
    fusedCut k r N heavy = cutAudit k r N heavy := by
  simp only [fusedCut, withTotals_eq, withNat_eq, fusedAll_eq, fusedFast_eq, cutAudit]

end Seed13Certificate

namespace Seed13Certificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK54)

theorem base_down : downward [79,157,313] := by
  intro x hx c hc hc2 hc5 hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl
  · change c ∣ 2^4 * 5 at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h))).elim
    · exact (hc5 ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h)).elim
  · change c ∣ 2 * 79 at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).elim
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h)
  · change c ∣ 2 * 157 at hd
    rcases hc.dvd_mul.mp hd with h | h
    · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).elim
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h))

theorem fixed_core {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha4 : padicValNat 2 n % 4 = 2)
    (h3m : 3 ∣ padicValNat 2 n)
    (verified : fastAudit 36 (totals [7,13,79,157,313]) 3 = true) :
    padicValNat 2 n < 128 := by
  by_contra! hm
  obtain ⟨hP, h5P, E⟩ := setup h hS
  rw [he] at E
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP E h5P
  generalize padicValNat 2 n = m at E ha4 hm h3m
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ := facts hP hK54 E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one ha4
  have h313 := S7 313 (by norm_num) (by decide) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by decide) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by decide) (by decide) 157 h157 (by norm_num)
  have hled : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 5 * 5 ^ 4 ∣ (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
          (2 ^ m + 1) * (∏ p ∈ P, (p + 1)) * (1 + 5 ^ 4) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul h5m hd).mul_right _
    rw [E] at h1
    have h2 : 5 ^ 4 * 5 ∣ 5 ^ 4 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 5 ^ 4 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (5 ^ 4) 5]
      exact h1
    have h3 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      omega
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h5P (h5 ▸ hp)
  have six : m % 12 = 6 := by omega
  have d13 : 13 ∣ 2^m+1 := by
    rw [add_comm]
    exact (show 13 ∣ 1+2^6 by decide).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul six)
  have h13 := S2 13 (by norm_num) (by decide) (by decide) d13
  have h7 := S1 7 (by norm_num) (by decide) (by decide) 13 h13 (by decide)
  have closed := S4 13 (by norm_num) (by decide) (by decide) d13
  have C : Ctx P m :=
    { hP := hP
      E := E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      closed13 := fun p hp hz => closed p hp (Nat.dvd_of_mod_eq_zero hz)
      hc313 := S8 313 (by norm_num) (by decide) (by decide) (by norm_num)
      led := hled
      hm := hm }
  have down : downward [7,13,79,157,313] := by
    intro x hx c hc hc2 hc5 hd
    rcases List.mem_cons.mp hx with rfl | hx
    · have hh : c ∣ 2^3 := hd
      exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hh))).elim
    rcases List.mem_cons.mp hx with rfl | hx
    · change c ∣ 2*7 at hd
      rcases hc.dvd_mul.mp hd with h | h
      · exact (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)).elim
      · have hv := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 7)).mp h
        simp [hv]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (base_down x hx c hc hc2 hc5 hd))
  refine fast_sound C h5P 36 [7,13,79,157,313] 3 verified ?_ down (by decide)
  refine ⟨?_, by decide, by simp, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hp hlt
    have := (hP p hp).1.two_le
    have := (hP p hp).2
    omega

end Seed13Certificate

namespace Seed13Certificate
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch0 : fastAudit 24 ⟨1464674414683868458887432634368000,734302812935704692631488874326717,[2557, 751, 487, 127, 73]⟩ 2558 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch1 : fastAudit 25 ⟨572585775873287122317213696000,287173567827807857892643282881,[1279, 751, 487, 127, 73]⟩ 1280 = true := by
  apply combine (heavy := [2557])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch0, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch2 : fastAudit 26 ⟨447332637401005564310323200,224529763743399419775327039,[751, 487, 127, 73]⟩ 752 = true := by
  apply combine (heavy := [1279])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch1, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch3 : fastAudit 27 ⟨594857230586443569561600,298974385810119067610289,[487, 127, 73, 47]⟩ 488 = true := by
  apply combine (heavy := [751])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch2, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch4 : fastAudit 28 ⟨1218969734808286003200,613910443141928270247,[127, 73, 61, 47]⟩ 128 = true := by
  apply combine (heavy := [487])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch3, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch5 : fastAudit 29 ⟨9523201053189734400,4833940497180537561,[73, 61, 47]⟩ 74 = true := by
  apply combine (heavy := [127])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch4, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch6 : fastAudit 30 ⟨128691906124185600,66218362975075857,[61, 47, 37]⟩ 62 = true := by
  apply combine (heavy := [73])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch5, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch7 : fastAudit 31 ⟨2075675905228800,1085546934017637,[47, 37, 31]⟩ 48 = true := by
  apply combine (heavy := [61])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch6, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch8 : fastAudit 32 ⟨43243248025600,23096743276971,[37, 31, 3]⟩ 38 = true := by
  apply combine (heavy := [47])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch7, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch9 : fastAudit 33 ⟨1137980211200,624236304783,[31, 19, 3]⟩ 32 = true := by
  apply combine (heavy := [37])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch8, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch10 : fastAudit 27 ⟨1319253037956415838434099200,660818968158754687950202353,[16381, 127, 73, 31, 23]⟩ 16382 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch11 : fastAudit 26 ⟨12327100386664749594328222924800,6174031619507245049518740584079,[16381, 9343, 127, 31, 23]⟩ 16382 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch12 : fastAudit 26 ⟨7645180071329132943375335424000,3828947391647280535868438165781,[10159, 9343, 8191, 31, 23]⟩ 10160 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch13 : fastAudit 27 ⟨752478353477276864505446400,376901997405973081589569659,[9343, 8191, 127, 31, 23]⟩ 9344 = true := by
  apply combine (heavy := [16381, 10159])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch11, branch12, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch14 : fastAudit 28 ⟨80530645706044184985600,40340575554529924177413,[8191, 127, 73, 31, 23]⟩ 8192 = true := by
  apply combine (heavy := [16381, 9343])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch10, branch13, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch15 : fastAudit 20 ⟨124028614007377134499343583316804637704816635645275047315925630976000,62113530634175175320646813070348889629587414004513133202485697340101,[67108351, 5200903, 1048573, 730111, 16381, 73]⟩ 67108352 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch16 : fastAudit 21 ⟨1848184470501929990760964943928359881417094486916845273088000,925570807635776586443717162270145628069260918130936240744251,[5200903, 1048573, 730111, 131071, 16381, 73]⟩ 5200904 = true := by
  apply combine (heavy := [67108351])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch15, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch17 : fastAudit 22 ⟨355358312805221936563521446257873608399058026627072000,177963482040671896100295883670613666140141609664886317,[1048573, 730111, 131071, 16381, 5119, 127, 73]⟩ 1048574 = true := by
  apply combine (heavy := [5200903])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch16, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch18 : fastAudit 23 ⟨338896742438036739956857070896163368917270528000,169719687652335026841522606123382602966261394929,[730111, 524287, 131071, 16381, 5119, 127, 73]⟩ 730112 = true := by
  apply combine (heavy := [1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch17, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch19 : fastAudit 24 ⟨464170897667805405139015754974803001344000,232457376552791324663677997076311140314639,[524287, 131071, 16381, 5119, 127, 73, 31, 23]⟩ 524288 = true := by
  apply combine (heavy := [730111])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch18, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch20 : fastAudit 19 ⟨140204776558131457849730576603720597261112673695518505964333298230946168832000,70214554163573859344699613556028986193511686468409909950851580948953449665643,[33554167, 33548287, 16252861, 5119, 127, 73, 23]⟩ 33554168 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch21 : fastAudit 20 ⟨4178460826629092929669142045295851092511448166305852255503200026624000,2092573305830356609499488202345448962971176917263656402224247764784429,[33548287, 16252861, 4194271, 5119, 127, 73, 23]⟩ 33548288 = true := by
  apply combine (heavy := [33554167])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch20, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch22 : fastAudit 21 ⟨124550642543342090352543236939418520924568435990112289947648000,62374967336792981695294552665101766983547533060738880713171667,[16252861, 4194271, 16381, 5119, 127, 73, 23]⟩ 16252862 = true := by
  apply combine (heavy := [33548287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch21, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch23 : fastAudit 22 ⟨7663305240845710149544322528513348659735647542575104000,3837783842290473147791921229443958634947258397197815247,[8126431, 4194271, 16381, 5119, 127, 73, 23]⟩ 8126432 = true := by
  apply combine (heavy := [16252861])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch22, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch24 : fastAudit 22 ⟨7105737478028843169563418939398357408722910598660096000,3558553830280522615355721068043959944460197621199007279,[7535167, 4194271, 253951, 16381, 127, 73]⟩ 7535168 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch25 : fastAudit 23 ⟨943009827787362294983126977314687264931971072000,472259450955834504445053582494450347876854968337,[4194271, 253951, 16381, 5119, 127, 73, 23]⟩ 4194272 = true := by
  apply combine (heavy := [8126431, 7535167])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch23, branch24, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch26 : fastAudit 21 ⟨1245272663136149484567564300665884540477250123225934889746432000,623632551914783401576554303207576678569697847650456395512371249,[260045791, 2620927, 131071, 16381, 127, 73, 23]⟩ 260045792 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch27 : fastAudit 21 ⟨732972808910986052100457270391970787668890267624335887826944000,367072783020491868719644099869648029819190502659333023780640657,[153064063, 8126431, 2620927, 131071, 127, 23]⟩ 153064064 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch28 : fastAudit 22 ⟨4788666848091698728843742646163966923476501104951296000,2398164375268751808317306328590323842502406999736659439,[8126431, 2620927, 131071, 16381, 127, 73, 23]⟩ 8126432 = true := by
  apply combine (heavy := [260045791, 153064063])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch26, branch27, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch29 : fastAudit 23 ⟨589270524640050975488842169129572107842224128000,295106717237708879619762516729708754372295414769,[2620927, 253951, 131071, 16381, 127, 73, 23]⟩ 2620928 = true := by
  apply combine (heavy := [8126431])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch28, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch30 : fastAudit 23 ⟨1169333697332601154485671179366494651499413504000,585602502855574315935186952000987608483996059241,[5200903, 253951, 131071, 16381, 73, 23]⟩ 5200904 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch31 : fastAudit 21 ⟨207479575344473842104270577027237550867512024308582117801984000,103905791061820919823163003134652378675533949031146606245648627,[15070333, 8126431, 131071, 16381, 127, 73]⟩ 15070334 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch32 : fastAudit 22 ⟨13767417188263633845425760107721404904994940676734976000,6894724294534229590226241393249397918117267152036163119,[8126431, 7535167, 131071, 16381, 127, 73]⟩ 8126432 = true := by
  apply combine (heavy := [15070333])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch31, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch33 : fastAudit 23 ⟨1694152758340146554530421236247519810046394368000,848432023176500186887237631532144666966010928049,[7535167, 253951, 131071, 16381, 127, 73]⟩ 7535168 = true := by
  apply combine (heavy := [8126431])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch32, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch34 : fastAudit 21 ⟨183341765687668257825222557857453680392913082594208319012864000,91817558534463878832017171370780060073728843922561676775285777,[33548287, 8126431, 2991103, 131071, 5119, 73]⟩ 33548288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch35 : fastAudit 22 ⟨5465011081568998627447771935708125564944270258864128000,2736877699134500632834611536820942901607132546665100271,[8126431, 2991103, 131071, 16381, 5119, 73]⟩ 8126432 = true := by
  apply combine (heavy := [33548287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch34, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch36 : fastAudit 23 ⟨672498223275479155851888250059574185195208704000,336787170054664911673354703537253057536221318641,[2991103, 253951, 131071, 16381, 5119, 73]⟩ 2991104 = true := by
  apply combine (heavy := [8126431])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch35, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch37 : fastAudit 24 ⟨224832778557843243114210756315920203776000,112596313150922890877831590399011019525647,[253951, 131071, 16381, 5119, 127, 73, 23]⟩ 253952 = true := by
  apply combine (heavy := [4194271, 2620927, 5200903, 7535167, 2991103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch25, branch29, branch30, branch33, branch36, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch38 : fastAudit 20 ⟨449148804141026692921554830003530955594628753285212749971496894464000,224933740628142526131036735647313792140252463987837871561583252154597,[29198713, 16777183, 4194271, 16381, 127, 73]⟩ 29198714 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch39 : fastAudit 21 ⟨15382485822527207633923700543918850521794513048938139877376000,7703549832081384070970413512654266376064330780190136173521869,[16777183, 4194271, 470947, 16381, 127, 73, 31]⟩ 16777184 = true := by
  apply combine (heavy := [29198713])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch38, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch40 : fastAudit 22 ⟨916869352003721699298505669599788052738440077246464000,459168254413233978014688968502892671318202273897241043,[4194271, 524287, 470947, 16381, 127, 73, 31]⟩ 4194272 = true := by
  apply combine (heavy := [16777183])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch39, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch41 : fastAudit 23 ⟨218600355914857619939409191773873523876954112000,109475104115407415976385161689097502597758293133,[524287, 470947, 131071, 16381, 127, 73, 31]⟩ 524288 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch40, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch42 : fastAudit 24 ⟨416947089986529579047029861018893287424000,208807588430396740671397844480403867724659,[470947, 131071, 16381, 127, 73, 31]⟩ 470948 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch41, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch43 : fastAudit 23 ⟨199511791919166790458472307866289725249683456000,99915526962050425540916067737331283263459078897,[524287, 429823, 131071, 16381, 5119, 127, 31]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch44 : fastAudit 24 ⟨380538543546994763295120826466159296512000,190574107239070252630555531106686382198031,[429823, 131071, 16381, 5119, 127, 31]⟩ 429824 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch43, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch45 : fastAudit 25 ⟨885335727058039484289199361753088000,443378105031769478670419058790912497,[131071, 16381, 5119, 127, 73, 31, 23]⟩ 131072 = true := by
  apply combine (heavy := [524287, 253951, 470947, 429823])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch19, branch37, branch42, branch44, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch46 : fastAudit 25 ⟨1009836063675576286767368021999616000,505728626748591468514497185086081521,[149503, 16381, 5119, 127, 31, 23]⟩ 149504 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch47 : fastAudit 25 ⟨1715337971174951500810323763396608000,859048249810582744297606567425372657,[253951, 16381, 5119, 127, 73, 23]⟩ 253952 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch48 : fastAudit 26 ⟨6754575554336849092782587904000,3382732298004665247617085845007,[16381, 5119, 127, 73, 31, 23]⟩ 16382 = true := by
  apply combine (heavy := [131071, 149503, 253951])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch45, branch46, branch47, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch49 : fastAudit 22 ⟨72188781326620003043046746261596906567552305463296000,36152283804492581162041253416013114309637216572919549,[524287, 524221, 131071, 18541, 5119, 31, 23]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch50 : fastAudit 23 ⟨137689173367729192815869801066583455214600192000,68955140609041576773868612832309621084705927427,[524221, 131071, 18541, 5119, 31, 23]⟩ 524222 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch49, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch51 : fastAudit 23 ⟨123696527080483703275040442928197109366652928000,61947569068019601383620842369034661184841893789,[470947, 262111, 131071, 18541, 31]⟩ 470948 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch52 : fastAudit 24 ⟨262654320817762689883045353050012123136000,131538302755978064163527620664394637156287,[262111, 131071, 18541, 5119, 31, 23]⟩ 262112 = true := by
  apply combine (heavy := [524221, 470947])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch50, branch51, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch53 : fastAudit 19 ⟨156214585549109618869022846233532870821700159654594960200799751241728000,78232371058050844636904735690196969923532995242992937383318790865894907,[2096893, 1048573, 507901, 131071, 18541, 5119, 23]⟩ 2096894 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch54 : fastAudit 20 ⟨74498084094431868691990556620188178716568486368216495540928512000,37308709151134962364271679904600268074495453627339562573444992599,[1048573, 1048447, 507901, 131071, 18541, 5119, 23]⟩ 1048574 = true := by
  apply combine (heavy := [2096893])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch53, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch55 : fastAudit 21 ⟨71047044933816658330256669171835443866211146154888921088000,35580459492219389936868181714196596779142180494195027502563,[1048447, 524287, 507901, 131071, 18541, 5119, 23]⟩ 1048448 = true := by
  apply combine (heavy := [1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch54, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch56 : fastAudit 22 ⟨67764013984305047394106974472587523526403928621056000,33936345368167766169265763280544077840026420500220829,[524287, 507901, 131071, 18541, 8191, 5119, 23]⟩ 524288 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch55, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch57 : fastAudit 23 ⟨129249599426851362980092953629660651257331712000,64728565400568326449570108128837979656231072867,[507901, 131071, 18541, 8191, 5119, 23]⟩ 507902 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch56, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch58 : fastAudit 18 ⟨1853545747385023169587773435753172639806381146544571511560438025902633254912000,928255730006715903835422159875637238140926241153414959225434431719856182400093,[8126431, 2620927, 2373247, 1048573, 262111, 131071, 23]⟩ 8126432 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch59 : fastAudit 19 ⟨228088507648254876136018050203726880358610168219529987030032125526016000,114226741112637996167742291773059691042836177548719106730301953184596803,[2620927, 2373247, 1048573, 262111, 253951, 131071, 23]⟩ 2620928 = true := by
  apply combine (heavy := [8126431])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch58, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch60 : fastAudit 20 ⟨87025857882496152559710930709934374526354851495168881796841472000,43582572544995719517461681219301297229123961693217364211327500989,[2373247, 1048573, 262111, 253951, 131071, 5119, 23]⟩ 2373248 = true := by
  apply combine (heavy := [2620927])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch59, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch61 : fastAudit 20 ⟨96108163853189753509122540165935831551784797972875142854868992000,48130995683398313014929458152927061971567298957385854371796089149,[2620927, 1048573, 262111, 253951, 131071, 18541, 23]⟩ 2620928 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch62 : fastAudit 21 ⟨36669517000539409517973229392770740574248814913219723264000,18364111508408403978794319014961905452371355233238413115587,[1048573, 262111, 253951, 131071, 18541, 5119, 23]⟩ 1048574 = true := by
  apply combine (heavy := [2373247, 2620927])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch60, branch61, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch63 : fastAudit 21 ⟨82994483825172236351188309752038839916262325305766576128000,41563698993771267730011817221405946204149793760870596716993,[2373247, 524287, 262111, 253951, 131071, 5119, 23]⟩ 2373248 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch64 : fastAudit 22 ⟨34970843260026864597036765543271853559451993767936000,17513431595519247566735285969562353267127186407849919,[524287, 262111, 253951, 131071, 18541, 5119, 23]⟩ 524288 = true := by
  apply combine (heavy := [1048573, 2373247])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch62, branch63, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch65 : fastAudit 23 ⟨66701590080312470621179133497756678694633472000,33404283523183385372392002795343682500476239937,[262111, 253951, 131071, 18541, 5119, 23]⟩ 262112 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch64, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch66 : fastAudit 20 ⟨69077742769480135334681825744266378927845323543004008926937088000,34594191877156290538051027338067423472053432459149883491617852553,[1048573, 1048447, 470947, 253951, 131071, 18541]⟩ 1048574 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch67 : fastAudit 21 ⟨65877794766492527312981082636291171560467190244087693312000,32991686680046396901361209317870499690582756240290264475261,[1048447, 524287, 470947, 253951, 131071, 18541]⟩ 1048448 = true := by
  apply combine (heavy := [1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch66, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch68 : fastAudit 22 ⟨62833631011259048911325199376880085193035029151744000,31467195461522038692810613524451402589337139827087363,[524287, 470947, 253951, 131071, 18541, 8191]⟩ 524288 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch67, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch69 : fastAudit 21 ⟨31913326857880493460159891413916149029712877376229081088000,15982220042102504974117203419682391826526922655317498755063,[524287, 507901, 470947, 131071, 18541, 8191]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch70 : fastAudit 22 ⟨60869840350876795692748816325981424388337855102976000,30483723689701451636445693712951860005163055073495049,[507901, 470947, 131071, 18541, 8191]⟩ 507902 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch69, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch71 : fastAudit 23 ⟨119845640203970048735285185579071207414693888000,60019026719186321028006823599386218978035197949,[470947, 253951, 131071, 18541, 8191]⟩ 470948 = true := by
  apply combine (heavy := [524287, 507901])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch68, branch70, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch72 : fastAudit 24 ⟨254477437432519192639707962618104774656000,127443272213617075866300928977966138393567,[253951, 131071, 18541, 8191, 5119, 23]⟩ 253952 = true := by
  apply combine (heavy := [507901, 262111, 470947])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch57, branch65, branch71, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch73 : fastAudit 25 ⟨1002069042309252113154091964694528000,501841978230513271718957314513296417,[131071, 18541, 8191, 5119, 31, 23]⟩ 131072 = true := by
  apply combine (heavy := [262111, 253951])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch52, branch72, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch74 : fastAudit 24 ⟨254477437432519192639707962618104774656000,127442495920884357011429389415183889079263,[524287, 63487, 18541, 8191, 5119, 23]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch75 : fastAudit 25 ⟨485377192368543992309013295398912000,243077733990894981205769720430191649,[63487, 18541, 8191, 5119, 23]⟩ 63488 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch74, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch76 : fastAudit 25 ⟨1941508769474175969236053181595648000,972322422302546527197480212846214177,[253951, 18541, 8191, 5119, 23]⟩ 253952 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch77 : fastAudit 24 ⟨94402920337870023076020695809942093824000,47277027243161963788827811728354115556319,[131071, 94207, 18541, 8191, 5119, 31]⟩ 131072 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch78 : fastAudit 24 ⟨188782793087766933353438847504696213504000,94542872853128651575508286042912815058879,[262111, 94207, 18541, 5119, 31]⟩ 262112 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch79 : fastAudit 21 ⟨105424861376550802364173034504215879150965342875506704384000,52796814036520221217191818996618535345581092839706307712483,[1048573, 1048447, 253951, 94207, 18541, 5119]⟩ 1048574 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch80 : fastAudit 22 ⟨100541174372577235716480700936906578983424482082816000,50351109590386383415548387185840695254961831784440671,[1048447, 524287, 253951, 94207, 18541, 5119]⟩ 1048448 = true := by
  apply combine (heavy := [1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch79, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch81 : fastAudit 23 ⟨95895241702571072400806430969305658443169792000,48024468180448209032548509543964258808467983393,[524287, 253951, 94207, 18541, 8191, 5119]⟩ 524288 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch80, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch82 : fastAudit 24 ⟨182905658154623169709790098131762806784000,91599578437856000687693018411603298972639,[253951, 94207, 18541, 8191, 5119]⟩ 253952 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch81, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch83 : fastAudit 25 ⟨720237124159774956329503599624192000,360697845008903295075400445013421089,[94207, 18541, 8191, 5119, 31]⟩ 94208 = true := by
  apply combine (heavy := [131071, 262111, 253951])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch77, branch78, branch82, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch84 : fastAudit 26 ⟨7645180071329132943375335424000,3828779655534124800443708482527,[18541, 8191, 5119, 31, 23]⟩ 18542 = true := by
  apply combine (heavy := [131071, 63487, 253951, 94207])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch73, branch75, branch76, branch83, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch85 : fastAudit 26 ⟨11076481363185515445520171008000,5547301002460125910917390699861,[26863, 8191, 5119, 127, 31]⟩ 26864 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch86 : fastAudit 27 ⟨412316906014946227126272000,206503406263638681864177147,[8191, 5119, 127, 73, 31, 23]⟩ 8192 = true := by
  apply combine (heavy := [16381, 18541, 26863])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch48, branch84, branch85, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch87 : fastAudit 28 ⟨50331653566277615616000,25211012851134010726917,[5119, 127, 73, 31, 23]⟩ 5120 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch86, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch88 : fastAudit 22 ⟨3166651161341015298156872470453750519162975813632000,1585859314631911694258689765928819028667050139044831,[524287, 131071, 94207, 63487, 16381, 5839, 127]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch89 : fastAudit 21 ⟨6747713129724940978081597451516819129818998289691836416000,3379255278806402873072116594049630992296717436994805393123,[1494781, 131071, 94207, 63487, 16381, 127]⟩ 1494782 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch90 : fastAudit 22 ⟨4514178742937057696762201746821154609714994085888000,2260702590417193470529874673313101378928898237932383,[747391, 131071, 94207, 63487, 16381, 127]⟩ 747392 = true := by
  apply combine (heavy := [1494781])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch89, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch91 : fastAudit 23 ⟨6039907763177900883020157757670880354238464000,3024792364929726837130597870877628147688289313,[131071, 94207, 63487, 16381, 5839, 127]⟩ 131072 = true := by
  apply combine (heavy := [524287, 747391])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch88, branch90, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch92 : fastAudit 24 ⟨46080839257643897117768537579886477312000,23077510394593211596238663555459469659103,[94207, 63487, 16381, 5839, 127]⟩ 94208 = true := by
  apply combine (heavy := [131071])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch91, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch93 : fastAudit 25 ⟨489139343342857263902943885656064000,244965983362098480964669966727095329,[63487, 16381, 5839, 127, 23]⟩ 63488 = true := by
  apply combine (heavy := [94207])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch92, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch94 : fastAudit 26 ⟨7704437741665468496455139328000,3858521955078968622941231539167,[16381, 5839, 127, 31, 23]⟩ 16382 = true := by
  apply combine (heavy := [63487])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch93, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch95 : fastAudit 19 ⟨349285289530149799467634230627683283346198124320714854283369871421997056000,174922073506340502074831977630814440534064411405842523107559978832118497723,[33554167, 2991103, 2096893, 524287, 11677, 31]⟩ 33554168 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch96 : fastAudit 20 ⟨10409594704602712827438732220321579225156115458464499977569697792000,5213125198618118044022132262464284705207088329918681131543512280669,[4194271, 2991103, 2096893, 524287, 11677, 31]⟩ 4194272 = true := by
  apply combine (heavy := [33554167])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch95, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch97 : fastAudit 21 ⟨2481859713581454142086810826842317147089200571270651969536000,1242915681561376945844017294653656071628916760485595978787139,[2991103, 2096893, 524287, 131071, 11677, 31]⟩ 2991104 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch96, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch98 : fastAudit 22 ⟨829747047772813697580161313963779643599554068086784000,415537573116464710791977840500195436810071990327847613,[2096893, 524287, 131071, 11677, 127, 31, 23]⟩ 2096894 = true := by
  apply combine (heavy := [2991103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch97, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch99 : fastAudit 22 ⟨414923778155371873888913826654211550992925158539264000,207793854839255389373361721435863169824234053484866493,[1048573, 1048447, 131071, 11677, 127, 31, 23]⟩ 1048574 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch100 : fastAudit 23 ⟨395702905236418101048580097021489709827751936000,198168229431098635358112140438351139905599375041,[1048447, 524287, 131071, 11677, 127, 31, 23]⟩ 1048448 = true := by
  apply combine (heavy := [2096893, 1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch98, branch99, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch101 : fastAudit 24 ⟨377417769156332122383351484309655519232000,189011203647965643812335902948218784455103,[524287, 131071, 11677, 8191, 127, 31, 23]⟩ 524288 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch100, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch102 : fastAudit 25 ⟨719867265999473805205061882609664000,360510948484256988657616730813883969,[131071, 11677, 8191, 127, 31, 23]⟩ 131072 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch101, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch103 : fastAudit 25 ⟨1394742827873980497584807397556224000,698492541283163678667214154213492289,[253951, 11677, 8191, 127, 23]⟩ 253952 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch104 : fastAudit 26 ⟨5492151382442274514809126912000,2750501243480685953854145698239,[11677, 8191, 127, 31, 23]⟩ 11678 = true := by
  apply combine (heavy := [131071, 253951])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch102, branch103, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch105 : fastAudit 27 ⟨470298970923298040315904000,235548620662900227271914507,[8191, 5839, 127, 31, 23]⟩ 8192 = true := by
  apply combine (heavy := [16381, 11677])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch94, branch104, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch106 : fastAudit 28 ⟨57409542349035405312000,28757004109742427941877,[5839, 127, 31, 23]⟩ 5840 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch105, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch107 : fastAudit 24 ⟨23022876524323148094895181446750228866662400,11529924783130356062810751704066819098956549,[1048447, 524287, 131071, 3967, 127, 73, 23]⟩ 1048448 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch108 : fastAudit 24 ⟨16286555995681228328941309607558705577984000,8156352284118643435776358283366325930156693,[741679, 524287, 131071, 8191, 3967, 23]⟩ 741680 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch109 : fastAudit 25 ⟨21959006573834036685553486149766348800,10997146048517813549765273498867199867,[524287, 131071, 8191, 3967, 127, 73, 23]⟩ 524288 = true := by
  apply combine (heavy := [1048447, 741679])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch107, branch108, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch110 : fastAudit 20 ⟨48058728816383655685769481302667070760155907344314013230550745088000,24067823716613371048428078223064748754501006576867676305687580386671,[2991103, 2031103, 1310719, 1048573, 262111, 131071, 73]⟩ 2991104 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch111 : fastAudit 21 ⟨16067220937949217307646100337088603659436752230719497961472000,8046471056534452691340979639639540582354070246617276738944657,[2031103, 1310719, 1048573, 262111, 131071, 127, 73, 23]⟩ 2031104 = true := by
  apply combine (heavy := [2991103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch110, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch112 : fastAudit 22 ⟨7910585050272766587848825238436142934796422157959168000,3961626296910817763225685570667534134090723240828887919,[1310719, 1048573, 262111, 131071, 3967, 127, 73, 23]⟩ 1310720 = true := by
  apply combine (heavy := [2031103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch111, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch113 : fastAudit 23 ⟨6035297432153905172614154997586168620907914854400,3022483306422519062610434098130517780005266758801,[1048573, 262111, 131071, 3967, 127, 73, 23]⟩ 1048574 = true := by
  apply combine (heavy := [1310719])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch112, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch114 : fastAudit 23 ⟨4268901765139998119755464543856427436456542208000,2137869653542621749594777046011431055879300958923,[741679, 524287, 262111, 131071, 3967, 23]⟩ 741680 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch115 : fastAudit 24 ⟨5755719131080787023723795361687557216665600,2882472947923052627342525602061580624339237,[524287, 262111, 131071, 3967, 127, 73, 23]⟩ 524288 = true := by
  apply combine (heavy := [1048573, 741679])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch113, branch114, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch116 : fastAudit 21 ⟨41469074619866777878750032583552650448458639247307867947008000,20767718581808182411851381674394786493186073726716668566564313,[10485751, 524287, 524221, 131071, 3967, 127, 73, 23]⟩ 10485752 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch117 : fastAudit 13 ⟨12014352558444221829957755052663832049864640119072566092404537803292630217904962601164322656771256155218351361423157669408229151473664000,6016787761313412858592126124229540377974870338541362317777078176173734161260311539923535577457224293428725496133778155867542497181588717,[98771621887, 85899272191, 68719345663, 34091033671, 2147483647, 3967, 73]⟩ 98771621888 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch118 : fastAudit 14 ⟨121637696423246383757486032106491757782328582097126716085342103674787742470010158968589788484523545290012433266556564144128000,60916158369829532154315166128051983903278864040643920521724764174963457753393806432145416264295592222775560143250623666531091,[85899272191, 68719345663, 34091033671, 2147483647, 48228331, 3967, 73]⟩ 85899272192 = true := by
  apply combine (heavy := [98771621887])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch117, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch119 : fastAudit 15 ⟨1416050372945706829179068256877784161684094634163844209598004688933461999477544525277248445496625905684745027584000,709158026791895850258929537011634305050416629561358148361319730834871210130085913851505129387570508277993241457901,[68719345663, 34091033671, 2147483647, 48228331, 10485751, 3967, 73]⟩ 68719345664 = true := by
  apply combine (heavy := [85899272191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch118, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch120 : fastAudit 16 ⟨20606284289571358121991507105829129241752126968620435809363947102752523663458503755249732837395398656000,10319627172668526377538909148556895289924475449255677939084041869464143621790322544612747433918628875027,[34091033671, 2147483647, 48228331, 10485751, 524287, 3967, 73]⟩ 34091033672 = true := by
  apply combine (heavy := [68719345663])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch119, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch121 : fastAudit 17 ⟨604448796942637865404045150357009956308494269719321399207233375283515036723480895315509248000,302707957530987309016022623861404102331610860390906623943771290332962565504320185639839745237,[2147483647, 48228331, 33554167, 10485751, 524287, 3967, 127, 73]⟩ 2147483648 = true := by
  apply combine (heavy := [34091033671])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch120, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch122 : fastAudit 18 ⟨281468404895923037735766335556753890732533424030673410374314233327058626675736576000,140959377247815339948906546370270964085069403273973626651682386633309047733260892971,[48228331, 33554167, 10485751, 524287, 3967, 127, 73]⟩ 48228332 = true := by
  apply combine (heavy := [2147483647])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch121, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch123 : fastAudit 19 ⟨5836162961139171011258824699903656023860278311733306687328813970324717568000,2922750473115383983511818942485713720532220019680416198762556942584412629441,[33554167, 10485751, 524287, 524221, 3967, 127, 73, 23]⟩ 33554168 = true := by
  apply combine (heavy := [48228331])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch122, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch124 : fastAudit 20 ⟨173932578544017870187060656664282542301757513753084465909833138176000,87105439783839187052738306466845495539562046635829648185352267650823,[10485751, 4194271, 524287, 524221, 3967, 127, 73, 23]⟩ 10485752 = true := by
  apply combine (heavy := [33554167])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch123, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch125 : fastAudit 17 ⟨13953778932174893423859316944110624271442500181101623906656483610754159348094824251129856000,6988052509254017479304820141144137212755831367185801640014545537443871862583710946959224871,[48228331, 33554167, 32243773, 1310719, 524287, 73]⟩ 48228332 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch126 : fastAudit 18 ⟨289327421321037879225417062819228835686096300844524830480483621344278698008772608000,144895176017059712875090372526972521872171594890683686317375269267432701798942844341,[33554167, 32243773, 1310719, 524287, 524221, 73, 23]⟩ 33554168 = true := by
  apply combine (heavy := [48228331])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch125, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch127 : fastAudit 19 ⟨8622696927578054661507836010692586258914132540688382751152811219884179456000,4318246851935251823569047997137658695928037638087802516968317802895619545523,[32243773, 4194271, 1310719, 524287, 524221, 73, 23]⟩ 32243774 = true := by
  apply combine (heavy := [33554167])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch126, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch128 : fastAudit 20 ⟨267422074338384044668835478461441463363256811708467586677440774144000,133924986134074688578444216101436351630686571267196382909913111064751,[16121887, 4194271, 1310719, 524287, 524221, 73, 23]⟩ 16121888 = true := by
  apply combine (heavy := [32243773])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch127, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch129 : fastAudit 21 ⟨16587515949644610151666819572338020420639121901136367321088000,8307029204092218769331667943177889265114348665711177786441073,[4194271, 1310719, 524287, 524221, 3967, 127, 73, 23]⟩ 4194272 = true := by
  apply combine (heavy := [10485751, 16121887])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch124, branch128, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch130 : fastAudit 22 ⟨3954802156284716430328509827769400844923534263189504000,1980565682115490098119951701541910206830781479239462063,[1310719, 524287, 524221, 131071, 3967, 127, 73, 23]⟩ 1310720 = true := by
  apply combine (heavy := [10485751, 4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch116, branch129, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch131 : fastAudit 18 ⟨17177413186286521881551119444283790780860849512183030976746545610712198654032084992000,8602448533515028546286058456554954599864737722070821776257496137786540913693829695617,[519962623, 83230711, 12058531, 1048573, 524221, 73]⟩ 519962624 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch132 : fastAudit 19 ⟨33035861412774395648774784712763875083569178834252192282087078648776491008000,16544359446227019564608316964650273717587461516576782435874234248153911850879,[83230711, 12058531, 1048573, 524221, 3967, 73]⟩ 83230712 = true := by
  apply combine (heavy := [519962623])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch131, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch133 : fastAudit 20 ⟨396919125391771196776194642102351294118079619867389723664590045184000,198777100993730782434482831279072861910160319507264361058675015381689,[12058531, 10403839, 1048573, 524221, 3967, 73]⟩ 12058532 = true := by
  apply combine (heavy := [83230711])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch132, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch134 : fastAudit 21 ⟨32916040310028716329333839484138806789920997005886763302912000,16484354602872504323659559466992526860042928902970383462021619,[10403839, 1048573, 524221, 131071, 3967, 73, 23]⟩ 10403840 = true := by
  apply combine (heavy := [12058531])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch133, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch135 : fastAudit 21 ⟨51007004652298405343151305169366658802975232469669058602598400,25544311304263780909436492067652502877262606132478836564212627,[16121887, 1048573, 524221, 131071, 73, 23]⟩ 16121888 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch136 : fastAudit 21 ⟨38151213916378106235408718521464314533679835509522418997657600,19106130053889798028831744827949842544676087308469917792718151,[12058531, 1048573, 524221, 3967, 127, 73]⟩ 12058532 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch137 : fastAudit 22 ⟨3163835690478584477398137561144616486789588940803276800,1584449221376119365520704373356078161152140945565419021,[1048573, 524221, 131071, 3967, 127, 73, 23]⟩ 1048574 = true := by
  apply combine (heavy := [10403839, 16121887, 12058531])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch134, branch135, branch136, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch138 : fastAudit 21 ⟨25704170223531315809243075485728487112763826789768737954201600,12872653816355235423493409918062102113451890846147778689081201,[4194271, 2031103, 524287, 524221, 127, 73, 23]⟩ 4194272 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch139 : fastAudit 20 ⟨76883846372285412842290200057664420716936333366184431169764222566400,38503433448061593740917408886145307817852291065585159280246847554703,[4194271, 2991103, 2031103, 524287, 524221, 73]⟩ 4194272 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch140 : fastAudit 21 ⟨18330677259911949640435861111931801446576744037149815550771200,9180006119790922842352677947167769516526779281926503862112593,[2991103, 2031103, 524287, 524221, 131071, 73]⟩ 2991104 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch139, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch141 : fastAudit 22 ⟨6128398497649011749653593158891098887426429852372172800,3069103979298246446997204023789140499851318821828102831,[2031103, 524287, 524221, 131071, 127, 73, 23]⟩ 2031104 = true := by
  apply combine (heavy := [4194271, 2991103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch138, branch140, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch142 : fastAudit 22 ⟨2842514049829639934298616438709256857288790251667456000,1423531159036894098694492091010278500381039555526724783,[942079, 524287, 524221, 131071, 3967, 127, 73]⟩ 942080 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch143 : fastAudit 20 ⟨5394124737380856395025003009997349935556038000608004018452679360512000,2701377675647835451339977675835543810736758861414447800494477854525641,[67108351, 29197087, 524287, 524221, 127, 73]⟩ 67108352 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch144 : fastAudit 21 ⟨80379335457095659196414225907340861768681758130612476051456000,40253971903553932525327252875510885534003940305647620524820791,[29197087, 524287, 524221, 131071, 127, 73]⟩ 29197088 = true := by
  apply combine (heavy := [67108351])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch143, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch145 : fastAudit 22 ⟨2752991512615766996914700051845610828336091535245312000,1378698220940805927842296489218629431559523054668009193,[912409, 524287, 524221, 131071, 127, 73]⟩ 912410 = true := by
  apply combine (heavy := [29197087])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch144, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch146 : fastAudit 22 ⟨9024982108209106791398107192901890521891909049044172800,4519714716482090195501005092881931402064188414830022831,[2991103, 524287, 524221, 131071, 3967, 73]⟩ 2991104 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch147 : fastAudit 23 ⟨3017274594333432335150535452094574619234874163200,1511052851233170571358126113638323856471739159377,[524287, 524221, 131071, 3967, 127, 73, 23]⟩ 524288 = true := by
  apply combine (heavy := [1310719, 1048573, 2031103, 942079, 912409, 2991103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch130, branch137, branch141, branch142, branch145, branch146, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch148 : fastAudit 24 ⟨5754994572321762724209853080929898489446400,2882110087095752081127562029267030951505071,[524221, 131071, 3967, 127, 73, 23]⟩ 524222 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch147, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch149 : fastAudit 21 ⟨35680134568502394849594348047558794488445973398434601972531200,17868614958839156050128396274778404396799407655168274919802643,[4194271, 3438583, 524287, 262111, 3967, 127]⟩ 4194272 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch150 : fastAudit 22 ⟨8506871888256745115623008724174015058738673457142169600,4260243307797506658517867890457818390084810365178662733,[3438583, 524287, 262111, 131071, 3967, 127]⟩ 3438584 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch149, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch151 : fastAudit 22 ⟨5024842062815923075115325236116011323807810021071257600,2516441500233508735032894952924662951441459632396681253,[2031103, 524287, 429823, 262111, 131071, 127]⟩ 2031104 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch152 : fastAudit 23 ⟨2473946219797668201685056617541992593096074854400,1238953169895130249442246381854914768695363865051,[524287, 429823, 262111, 131071, 3967, 127]⟩ 524288 = true := by
  apply combine (heavy := [3438583, 2031103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch150, branch151, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch153 : fastAudit 23 ⟨2473634787053629341170775890657612688327809433600,1238797203965757446766492094105643044668764132433,[524221, 429823, 131071, 3967, 127]⟩ 524222 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch154 : fastAudit 24 ⟨4718677939982735064859498248180375276748800,2363120142012161753852844685935212524238373,[429823, 262111, 131071, 3967, 127]⟩ 429824 = true := by
  apply combine (heavy := [524287, 524221])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch152, branch153, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch155 : fastAudit 25 ⟨10978163015519689605186072085738291200,5497891322735548711569284765904133851,[262111, 131071, 3967, 127, 73, 23]⟩ 262112 = true := by
  apply combine (heavy := [524287, 524221, 429823])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch115, branch148, branch154, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch156 : fastAudit 21 ⟨1028288165582719873360425196392004793493396390778621598367744000,514966716268876155338365176897896297346585786356008548764638383,[33554167, 2031103, 524287, 163819, 127, 73, 23]⟩ 33554168 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch157 : fastAudit 22 ⟨30645616532131563308630546178108329000838178755575808000,15347325304451043452765946384480243462655049262763952649,[4194271, 2031103, 524287, 163819, 127, 73, 23]⟩ 4194272 = true := by
  apply combine (heavy := [33554167])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch156, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch158 : fastAudit 23 ⟨7306540093759194279395934783940652633123979264000,3659116281339723506842058222866439355648466506519,[2031103, 524287, 163819, 131071, 127, 73, 23]⟩ 2031104 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch157, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch159 : fastAudit 24 ⟨3597324456925491889827372101054723260416000,1801541468522139697908997339310925815012073,[524287, 163819, 131071, 3967, 127, 73, 23]⟩ 524288 = true := by
  apply combine (heavy := [2031103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch158, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch160 : fastAudit 25 ⟨6861351884699806003241295053586432000,3436174210922909967077187378880128279,[163819, 131071, 3967, 127, 73, 23]⟩ 163820 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch159, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch161 : fastAudit 23 ⟨39264981363257741970935334061497032123873230848000,19663904596682882084925782102744122434497198108139,[11960239, 524287, 131071, 8191, 3967, 127, 23]⟩ 11960240 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch162 : fastAudit 22 ⟨411863784659278005228211395414519380633344665427378176000,206261383916476862152637172472916373539558156645818595409,[12058531, 10403839, 524287, 149503, 8191, 3967]⟩ 12058532 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch163 : fastAudit 23 ⟨34155383479454879352495925326110954520280301568000,17105017511376540156726982123520383497754258511739,[10403839, 524287, 149503, 131071, 8191, 3967, 23]⟩ 10403840 = true := by
  apply combine (heavy := [12058531])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch162, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch164 : fastAudit 22 ⟨887974447205102170417530222201938272848523066540975718400,444697629898048632693406579114615182423546107314693772421,[16777183, 16121887, 149503, 131071, 8191, 23]⟩ 16777184 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch165 : fastAudit 23 ⟨52927502446483400934121615534641467414824982937600,26506096398784505878812109226835946322070046402587,[16121887, 524287, 149503, 131071, 8191, 23]⟩ 16121888 = true := by
  apply combine (heavy := [16777183])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch164, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch166 : fastAudit 24 ⟨3282959318814483820636988393334668210995200,1644106325691558679130557683901142981716101,[524287, 149503, 131071, 8191, 3967, 127, 23]⟩ 524288 = true := by
  apply combine (heavy := [11960239, 10403839, 16121887])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch161, branch163, branch165, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch167 : fastAudit 23 ⟨16670079510703433365077674184139044855062986752000,8348382780050932908055851373072163762703960722811,[2031103, 1310719, 149503, 131071, 8191, 127, 23]⟩ 2031104 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch168 : fastAudit 24 ⟨8207398297036209551592470983336670527488000,4110270518063797310158988181826408489724037,[1310719, 149503, 131071, 8191, 3967, 127, 23]⟩ 1310720 = true := by
  apply combine (heavy := [2031103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch167, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch169 : fastAudit 17 ⟨4171890570852324520009523012450023489382978044213328629307658590210137474682223998697360850944000,2089282797965979255620901943349723064949947882162195049497130959744273294649264851157911944666379,[4159700983, 151895047, 33554167, 10485751, 1048447, 23]⟩ 4159700984 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch170 : fastAudit 18 ⟨1002930399780948418288886077406092584029587556578400595274051696166374605613292322816000,502267544351030881687993183174850110361874509325084112541637216942300896787624902979213,[519962623, 151895047, 33554167, 10485751, 1048447, 23]⟩ 519962624 = true := by
  apply combine (heavy := [4159700983])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch169, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch171 : fastAudit 19 ⟨1928850947142209241349020650772953603737463169234257490157699673748808925184000,965968556457241507699666295388409313339960032713897807499977199211684292137331,[151895047, 33554167, 10485751, 1048447, 3967, 23]⟩ 151895048 = true := by
  apply combine (heavy := [519962623])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch170, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch172 : fastAudit 20 ⟨12698576895951270520346526706867715685750750539505787510318964932608000,6359447365372233024159545474767253690240209298686992785880484958878773,[33554167, 10485751, 1048447, 149503, 3967, 127, 23]⟩ 33554168 = true := by
  apply combine (heavy := [151895047])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch171, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch173 : fastAudit 21 ⟨378450060092423406843123832093459020821221093591287601299456000,189527797408060615069345797640193353339399225696379015634048819,[10485751, 4194271, 1048447, 149503, 3967, 127, 23]⟩ 10485752 = true := by
  apply combine (heavy := [33554167])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch172, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch174 : fastAudit 22 ⟨36091837771141584012584298397812481243235687205961728000,18074794777032242618515907696090947929184969745741532069,[4194271, 1310719, 1048447, 149503, 3967, 127, 23]⟩ 4194272 = true := by
  apply combine (heavy := [10485751])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch173, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch175 : fastAudit 23 ⟨8605030329731019831948023017537365541203738624000,4309400793852434098444260682271352501825697420539,[1310719, 1048447, 149503, 131071, 3967, 127, 23]⟩ 1310720 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch174, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch176 : fastAudit 23 ⟨13766354727349088363260511609906003249478814924800,6894194986739043299127487367490685006939543976433,[2096893, 149503, 131071, 3967, 127, 23]⟩ 2096894 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch177 : fastAudit 22 ⟨27960898152137642770971878172926522824029418909020979200,14002820120150631061987736974572432789649928589164995599,[2096893, 2031103, 149503, 131071, 127, 23]⟩ 2096894 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch178 : fastAudit 23 ⟨13334435671110529559897580980691691055451262156800,6677889677799788096954750182566508061999314504443,[2031103, 1048447, 149503, 131071, 127, 23]⟩ 2031104 = true := by
  apply combine (heavy := [2096893])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch177, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch179 : fastAudit 24 ⟨6565117133889022698934954084424869950259200,3287814393361532180768159065574964963371781,[1048447, 149503, 131071, 3967, 127, 23]⟩ 1048448 = true := by
  apply combine (heavy := [1310719, 2096893, 2031103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch175, branch176, branch178, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch180 : fastAudit 25 ⟨6261747968319862023614861284894310400,3135889933741555062648049034023622523,[149503, 131071, 8191, 3967, 127, 23]⟩ 149504 = true := by
  apply combine (heavy := [524287, 1310719, 1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch166, branch168, branch179, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch181 : fastAudit 20 ⟨50005702189539562558521857699259156480374137723896340918132801536000,25042855702786033310628760932909334403322184661848778455309152061389,[4194271, 2096893, 1048573, 235519, 3967, 127, 73]⟩ 4194272 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch182 : fastAudit 21 ⟨11922379423542288759174859832471321955365350106978360229888000,5970729049884004469579757944326757713872609724514409883221459,[2096893, 1048573, 235519, 131071, 3967, 127, 73]⟩ 2096894 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch181, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch183 : fastAudit 22 ⟨5685733004883550985016343140125977734384928426033152000,2847417130909399988258703684130166734245671917696520463,[1048573, 1048447, 235519, 131071, 3967, 127, 73]⟩ 1048574 = true := by
  apply combine (heavy := [2096893])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch182, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch184 : fastAudit 23 ⟨5422347879008587839309713134338613902676328448000,2715516354998078329557125430590113167367147463931,[1048447, 524287, 235519, 131071, 3967, 127, 73]⟩ 1048448 = true := by
  apply combine (heavy := [1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch183, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch185 : fastAudit 24 ⟨5171785228269392320181557057992970469376000,2590036840200866929427167449179704045475973,[524287, 235519, 131071, 8191, 3967, 127, 73]⟩ 524288 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch184, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch186 : fastAudit 25 ⟨9864397484339508667338480106340352000,4940112648608237338379871042348377979,[235519, 131071, 8191, 3967, 127, 73]⟩ 235520 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch185, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch187 : fastAudit 21 ⟨13600637234593766503422133837142306803223749430490565705728000,6811211888699586781033587427332398786644538578079656656267249,[1310719, 1048573, 1048447, 429823, 131071, 3967, 127]⟩ 1310720 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch188 : fastAudit 22 ⟨10376462733912480547654826230729909365252494377510502400,5196546238133106166183283699505690225475131266182649871,[1048573, 1048447, 429823, 131071, 3967, 127]⟩ 1048574 = true := by
  apply combine (heavy := [1310719])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch187, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch189 : fastAudit 23 ⟨9895784879190672806740226470167970372384299417600,4955826860059439033985505729697112385570800760827,[1048447, 524287, 429823, 131071, 3967, 127]⟩ 1048448 = true := by
  apply combine (heavy := [1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch188, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch190 : fastAudit 24 ⟨9438508041591640984331341630837171106611200,4726826306012072173400759151103596448433541,[524287, 429823, 131071, 8191, 3967, 127]⟩ 524288 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch189, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch191 : fastAudit 25 ⟨18002525408919603317892726194071142400,9015722888441010693381218971867691643,[429823, 131071, 8191, 3967, 127]⟩ 429824 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch190, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch192 : fastAudit 26 ⟨41883481166523049708468410777600,20975431487940409641599493214341,[131071, 8191, 3967, 127, 73, 23]⟩ 131072 = true := by
  apply combine (heavy := [524287, 262111, 163819, 149503, 235519, 429823])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch109, branch155, branch160, branch180, branch186, branch191, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch193 : fastAudit 23 ⟨26902884606277122191786513762241610390431596544000,13472970440023056442393043642534556110033464819539,[2991103, 655351, 524287, 8191, 3967, 73]⟩ 2991104 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch194 : fastAudit 24 ⟨8994299297609552256219280159513547636736000,4504348543003385855449659755125301973898413,[655351, 524287, 8191, 3967, 127, 73, 23]⟩ 655352 = true := by
  apply combine (heavy := [2991103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch193, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch195 : fastAudit 17 ⟨434446962823555640721430562009759618468078421890377971293966463879225671594797949120327058456576000,217571039087370963912703296234254650892808779630320758429639329855047500092010317500867210533501561,[2147483647, 2147477503, 519962623, 167770111, 23928823, 1048447, 73]⟩ 2147483648 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch196 : fastAudit 18 ⟨202305131975354459472666756254508913712612549723302000804788649025943908651730953306112000,101314410189485817263922241282731710083568696730718694236296240282870708208010078272259463,[2147477503, 519962623, 167770111, 23928823, 1048447, 73]⟩ 2147477504 = true := by
  apply combine (heavy := [2147483647])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch195, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch197 : fastAudit 19 ⟨94205937709955381899389040703314819782443946720524994521567127450543905046528000,47178333671924765799943395859980615630956249757145276243807169831324984179827321,[519962623, 167770111, 23928823, 1048573, 1048447, 73]⟩ 519962624 = true := by
  apply combine (heavy := [2147477503])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch196, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch198 : fastAudit 20 ⟨181178287364661391314520792754740040281133643022243449793743496937472000,90734086615154193111960272305920373109119133274980183034823966243675527,[167770111, 23928823, 1048573, 1048447, 3967, 73]⟩ 167770112 = true := by
  apply combine (heavy := [519962623])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch197, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch199 : fastAudit 21 ⟨1079919928554743954122894027481724756082499623188207979462656000,540823905249452884441140247597025033315494040979565084956187257,[23928823, 1048573, 1048447, 81919, 3967, 73]⟩ 23928824 = true := by
  apply combine (heavy := [167770111])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch198, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch200 : fastAudit 22 ⟨45130505726263185943567223674749948266680369381638144000,22601358422411870589754466719780786264142370938159602959,[2991103, 1048573, 1048447, 81919, 3967, 73]⟩ 2991104 = true := by
  apply combine (heavy := [23928823])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch199, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch201 : fastAudit 23 ⟨15088243580384762931535387493965421552269787136000,7556195297324054233423077279445337142900920141553,[1048573, 1048447, 81919, 3967, 127, 73, 23]⟩ 1048574 = true := by
  apply combine (heavy := [2991103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch200, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch202 : fastAudit 23 ⟨29226160375036777117583739135762610532495917056000,14636473509217554262477016413271429463621023621883,[2031103, 1048447, 524287, 81919, 127, 73, 23]⟩ 2031104 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch203 : fastAudit 24 ⟨14389297827701967559309488404218893041664000,7206170001825389585105736347822552309568261,[1048447, 524287, 81919, 3967, 127, 73, 23]⟩ 1048448 = true := by
  apply combine (heavy := [1048573, 2031103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch201, branch202, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch204 : fastAudit 25 ⟨13724379108646272928470928843603968000,6873184816996366611860910802188906363,[524287, 81919, 8191, 3967, 127, 73, 23]⟩ 524288 = true := by
  apply combine (heavy := [655351, 1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch194, branch203, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch205 : fastAudit 23 ⟨36532254512979701914906956882668110537895706624000,18295375530461814623419186787873520744198313999059,[2031103, 1048447, 655351, 127, 73, 23]⟩ 2031104 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch206 : fastAudit 24 ⟨17986402721367149055344756783831901536256000,9007605980820182247487787073266850939710253,[1048447, 655351, 3967, 127, 73, 23]⟩ 1048448 = true := by
  apply combine (heavy := [2031103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch205, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch207 : fastAudit 25 ⟨17155264468402008545340118712451072000,8591379421964278830964070738212662099,[655351, 8191, 3967, 127, 73, 23]⟩ 655352 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch206, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch208 : fastAudit 21 ⟨42839982322159173991577131469622896178241662120963790188614516736000,21454263169752692679297064228601260619212035833060681872794478092723,[519962623, 167770111, 23928823, 262111, 73]⟩ 519962624 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch209 : fastAudit 22 ⟨82390503364640251510803075471868716814233290200804491264000,41261164208244815857268002566794614810634255595446293978701,[167770111, 23928823, 262111, 3967, 73]⟩ 167770112 = true := by
  apply combine (heavy := [519962623])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch208, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch210 : fastAudit 23 ⟨491091663362782111695813110453599249038072348672000,245938707212542857870958925256922639877339388512691,[23928823, 262111, 81919, 3967, 73]⟩ 23928824 = true := by
  apply combine (heavy := [167770111])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch209, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch211 : fastAudit 24 ⟨20523017067733128535519050599962591100928000,10277927469000161766040850620062785364634917,[2991103, 262111, 81919, 3967, 73]⟩ 2991104 = true := by
  apply combine (heavy := [23928823])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch210, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch212 : fastAudit 25 ⟨6861351884699806003241295053586432000,3436166346996463099412106711157317339,[262111, 81919, 3967, 127, 73, 23]⟩ 262112 = true := by
  apply combine (heavy := [2991103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch211, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch213 : fastAudit 26 ⟨26177175729076906067792756736000,13109584668314046718421228834949,[81919, 8191, 3967, 127, 73, 23]⟩ 81920 = true := by
  apply combine (heavy := [524287, 655351, 262111])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch204, branch207, branch212, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch214 : fastAudit 26 ⟨83756736873776928750504090009600,41945902012920849856713420710181,[262111, 3967, 127, 73, 23]⟩ 262112 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch215 : fastAudit 20 ⟨403054408117115152608394010787948762235713903436582091086548627194118144000,201849647704624649409038202771308739449287505626536173533874917836840801357,[2147483647, 67108351, 38273023, 10485751, 126943, 8191, 127, 23]⟩ 2147483648 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch216 : fastAudit 21 ⟨187686834538874753102843654708912951050193004047769164241174528000,93993566836518336201811460299939010175516137761088233112806058931,[67108351, 38273023, 10485751, 126943, 8191, 127, 23]⟩ 67108352 = true := by
  apply combine (heavy := [2147483647])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch215, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch217 : fastAudit 22 ⟨2796773113112280765035679235706949725873062775372120064000,1400623997399643096606731706161860692650846654853555157581,[38273023, 10485751, 131071, 126943, 8191, 127, 23]⟩ 38273024 = true := by
  apply combine (heavy := [67108351])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch216, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch218 : fastAudit 23 ⟨73074265391526960739649922506958157418474766336000,36595593648289634623497906244872810090042969818547,[10485751, 131071, 126943, 8191, 127, 73, 23]⟩ 10485752 = true := by
  apply combine (heavy := [38273023])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch217, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch219 : fastAudit 24 ⟨6968910326271969882527254364489848455168000,3490030771118791074048764484763448043925797,[1310719, 131071, 126943, 8191, 127, 73, 23]⟩ 1310720 = true := by
  apply combine (heavy := [10485751])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch218, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch220 : fastAudit 24 ⟨15903271143000331270986023436464724482457600,7964362696799031171410868078260408016157989,[2991103, 131071, 126943, 8191, 73]⟩ 2991104 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch221 : fastAudit 25 ⟨5316856633203102022191813937751654400,2662684199373619421133564467108089563,[131071, 126943, 8191, 127, 73, 23]⟩ 131072 = true := by
  apply combine (heavy := [1310719, 2991103])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch219, branch220, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch222 : fastAudit 25 ⟨21267426532812408088767255751006617600,10650797741964254529589711788013358811,[524287, 126943, 8191, 127, 73, 23]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch223 : fastAudit 24 ⟨5573745963964949396225704875988502760652800,2791339814193803789050027135531465465868943,[524221, 126943, 127, 73, 23]⟩ 524222 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch224 : fastAudit 24 ⟨4570067233376833496654694714485241387417600,2288695136128127881219657002438935260007109,[429823, 262111, 126943, 127]⟩ 429824 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch225 : fastAudit 25 ⟨10632415205704738443303991202178662400,5324738639226211443360771765212506683,[262111, 126943, 127, 73, 23]⟩ 262112 = true := by
  apply combine (heavy := [524221, 429823])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch223, branch224, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch226 : fastAudit 24 ⟨6358354411654724864910879602762074973798400,3184266714502010205333387372197379873086373,[1048447, 149503, 126943, 127, 23]⟩ 1048448 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch227 : fastAudit 25 ⟨6064539597247288244062537772747980800,3037127021682555441842446372775524059,[149503, 126943, 8191, 127, 23]⟩ 149504 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch226, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch228 : fastAudit 26 ⟨40564396920800033738646041395200,20314823258948351817973193666853,[126943, 8191, 127, 73, 23]⟩ 126944 = true := by
  apply combine (heavy := [131071, 524287, 262111, 149503])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch221, branch222, branch225, branch227, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch229 : fastAudit 25 ⟨25046991873279448094459445139577241600,12543631510338356151479409510121559931,[524287, 149503, 8191, 3967, 127, 23]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch230 : fastAudit 22 ⟨3608750084452135419532250655680578180244374885603737600,1807264093074699769616786824925832207938663226685283853,[1048573, 524221, 149503, 3967, 127, 23]⟩ 1048574 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch231 : fastAudit 23 ⟨3441578834161571257281079500045374175064778342400,1723546279634035751079597533911165181574066113361,[524287, 524221, 149503, 3967, 127, 23]⟩ 524288 = true := by
  apply combine (heavy := [1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch230, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch232 : fastAudit 24 ⟨6564290684054510607301863670435665464524800,3287409910285846780636555043156067538531503,[524221, 149503, 3967, 127, 23]⟩ 524222 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch231, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch233 : fastAudit 25 ⟨12521967189577145955915363472795238400,6271038188637705816128226536434190043,[262111, 149503, 3967, 127, 23]⟩ 262112 = true := by
  apply combine (heavy := [524221])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch232, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch234 : fastAudit 26 ⟨47773345705565353573721781043200,23925124045300295737791342356613,[149503, 8191, 3967, 127, 23]⟩ 149504 = true := by
  apply combine (heavy := [524287, 262111])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch229, branch233, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch235 : fastAudit 23 ⟨218567353490229901778538402275864723767333119590400,109458531021695674581472800442036313338408401743859,[16777183, 1048447, 74167, 3967, 23]⟩ 16777184 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch236 : fastAudit 24 ⟨13027654312561029418199049511280601307545600,6524249692078561375975501992321137186046573,[1048447, 524287, 74167, 3967, 23]⟩ 1048448 = true := by
  apply combine (heavy := [16777183])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch235, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch237 : fastAudit 25 ⟨12425656124634726203110740362212147200,6222774915735904033275408287038960659,[524287, 74167, 8191, 3967, 23]⟩ 524288 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch236, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch238 : fastAudit 26 ⟨23700058221120312124463539814400,11869023866195240456611375614957,[74167, 8191, 3967, 23]⟩ 74168 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch237, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch239 : fastAudit 22 ⟨22742932019534203940065372560503910937539713704132608000,11389674190576533310350210906073503486295765813876582671,[1310719, 1048573, 1048447, 94207, 3967, 127, 73]⟩ 1310720 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch240 : fastAudit 23 ⟨17351480117442477371265695618060234785110255206400,8689638427898377387029722546231117032938231469809,[1048573, 1048447, 94207, 3967, 127, 73]⟩ 1048574 = true := by
  apply combine (heavy := [1310719])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch239, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch241 : fastAudit 24 ⟨16547692501857262693205911664851726997913600,8287108697151631204531990186883619006915333,[1048447, 524287, 94207, 3967, 127, 73]⟩ 1048448 = true := by
  apply combine (heavy := [1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch240, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch242 : fastAudit 24 ⟨11705962121895882861426566280432819634176000,5862360702443447003182880917984080894341781,[741679, 524287, 94207, 8191, 3967]⟩ 741680 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch243 : fastAudit 25 ⟨15783035974943213867741568170144563200,7904175124876728346337001476358479739,[524287, 94207, 8191, 3967, 127, 73]⟩ 524288 = true := by
  apply combine (heavy := [1048447, 741679])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch241, branch242, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch244 : fastAudit 23 ⟨98990687687676663805216931833378601976070353715200,49574537790043299165254311481816434743237741341733,[23928577, 524287, 262111, 3967, 73]⟩ 23928578 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch245 : fastAudit 24 ⟨4136923125464315673301477916212931749478400,2071771246156564143586737793969797482869029,[524287, 262111, 94207, 3967, 127, 73]⟩ 524288 = true := by
  apply combine (heavy := [23928577])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch244, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch246 : fastAudit 24 ⟨4136402348856266958025831901918364539289600,2071510440715562682109576001488957777452207,[524221, 94207, 3967, 127, 73]⟩ 524222 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch247 : fastAudit 25 ⟨7890554667404776903727489311624396800,3951597590931234502451401224844021467,[262111, 94207, 3967, 127, 73]⟩ 262112 = true := by
  apply combine (heavy := [524287, 524221])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch245, branch246, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch248 : fastAudit 26 ⟨30103752088438441977961670246400,15076046373220637449215794929797,[94207, 8191, 3967, 127, 73]⟩ 94208 = true := by
  apply combine (heavy := [524287, 262111])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch243, branch247, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch249 : fastAudit 27 ⟨319545602161583326022860800,160031063224820209211797371,[8191, 3967, 127, 73, 23]⟩ 8192 = true := by
  apply combine (heavy := [131071, 81919, 262111, 126943, 149503, 74167, 94207])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch192, branch213, branch214, branch228, branch234, branch238, branch248, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch250 : fastAudit 23 ⟨29229672705841218190404532871962313416117321728000,14638237421863747948162778773892377950579095379027,[1310719, 1048573, 131071, 7933, 127, 73, 23]⟩ 1310720 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch251 : fastAudit 24 ⟨22300470509217237999271036431856013043302400,11168097373932740692827966004835802296738733,[1048573, 131071, 7933, 127, 73, 23]⟩ 1048574 = true := by
  apply combine (heavy := [1310719])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch250, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch252 : fastAudit 23 ⟨28305595196577554983981418943230959510962044928000,14175458415981674649993174829908952543800838632177,[1310719, 1015423, 524287, 131071, 127, 73, 23]⟩ 1310720 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch253 : fastAudit 22 ⟨24332801888322565410976281776239508580135536223584256000,12185867568974301924712993351657496723498312016483159981,[1074559, 1048573, 1015423, 131071, 127]⟩ 1074560 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch254 : fastAudit 23 ⟨22644432966351404678171792897780960188482296217600,11340342939730905352533451724528384875561334479059,[1048573, 1015423, 131071, 127, 73, 23]⟩ 1048574 = true := by
  apply combine (heavy := [1074559])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch253, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch255 : fastAudit 24 ⟨21595455319654506671128401903710143669862400,10815024742894300494608817625981581516557583,[1015423, 524287, 131071, 127, 73, 23]⟩ 1015424 = true := by
  apply combine (heavy := [1310719, 1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch252, branch254, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch256 : fastAudit 25 ⟨21267426532812408088767255751006617600,10650758100707094968903420176597911921,[524287, 131071, 7933, 127, 73, 23]⟩ 524288 = true := by
  apply combine (heavy := [1048573, 1015423])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch251, branch255, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch257 : fastAudit 24 ⟨9141250342039560494346296935920668403302400,4577940799120225680818974770565844295619983,[524287, 429823, 131071, 7933, 127]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch258 : fastAudit 25 ⟨17435551342085953701679796096650444800,8731745778781899381100379697695812209,[429823, 131071, 7933, 127]⟩ 429824 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch257, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch259 : fastAudit 26 ⟨40564396920800033738646041395200,20314747649106491232671075530383,[131071, 7933, 127, 73, 23]⟩ 131072 = true := by
  apply combine (heavy := [524287, 429823])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch256, branch258, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch260 : fastAudit 26 ⟨46268765237787538483143140966400,23171530832788090109620158578319,[149503, 7933, 127, 23]⟩ 149504 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch261 : fastAudit 27 ⟨309481788031006116780441600,154990407100781189070588273,[7933, 127, 73, 23]⟩ 7934 = true := by
  apply combine (heavy := [131071, 149503])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch259, branch260, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch262 : fastAudit 27 ⟨396311440180869945360384000,198480719240745758195903979,[10159, 3967, 73, 23]⟩ 10160 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch263 : fastAudit 19 ⟨629747888484546841666449900449115651162250404554832978534723239138033664000,315377745871096889508166295949869904372572974406178407283281817981826816977,[67108351, 10485613, 524287, 126943, 9343, 127, 23]⟩ 67108352 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch264 : fastAudit 20 ⟨9384046392385657774258111724292017350720375379726698973843423232000,4699530552778697982135878975030542836204885654337988535633692116527,[10485613, 524287, 131071, 126943, 9343, 127, 23]⟩ 10485614 = true := by
  apply combine (heavy := [67108351])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch263, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch265 : fastAudit 21 ⟨894944863732887532790937347521281762872481800276712357888000,448188441894498488751766727899507910143630673222251148848779,[5242807, 524287, 131071, 126943, 9343, 127, 23]⟩ 5242808 = true := by
  apply combine (heavy := [10485613])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch264, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch266 : fastAudit 19 ⟨1311251150810832181576758440230142247804790400543949154541406666029531136000,656674579177754266975586964440854408273234017353448758996852362749457212831,[109163611, 16777183, 4194271, 655351, 126943]⟩ 109163612 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch267 : fastAudit 20 ⟨12011797033711491532331840029534221053484291089085153709840662528000,6015508035711224933513668437011069634488676060316919701354074507021,[16777183, 4194271, 655351, 126943, 9343, 127, 23]⟩ 16777184 = true := by
  apply combine (heavy := [109163611])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch266, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch268 : fastAudit 21 ⟨715960260894289025639334946170598179854514982316767444992000,358552924868926144127632656627222200204210448221070229808787,[4194271, 655351, 524287, 126943, 9343, 127, 23]⟩ 4194272 = true := by
  apply combine (heavy := [16777183])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch267, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch269 : fastAudit 19 ⟨10239571378204335783985837858230842225625236427433111321566907088441966592000,5127977356115878629114980558433939022078384647991682348276734313618073264003,[259979263, 67108351, 3438223, 655351, 524287, 127]⟩ 259979264 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch270 : fastAudit 20 ⟨39386108032848095854236428095399340101313758728977366908642787328000,19724563016842918848935195875349254382948168631402275912585898489981,[67108351, 3438223, 655351, 524287, 126943, 127]⟩ 67108352 = true := by
  apply combine (heavy := [259979263])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch269, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch271 : fastAudit 21 ⟨586903222312002176036694033186798270672982086178742206464000,293921139812285342087085344644353642111518559462178945696131,[3438223, 655351, 524287, 131071, 126943, 127]⟩ 3438224 = true := by
  apply combine (heavy := [67108351])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch270, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch272 : fastAudit 22 ⟨170699530429664319729224748936310801935238101467136000,85486351470595520443870378577641311256285168083099597,[655351, 524287, 131071, 126943, 9343, 127, 23]⟩ 655352 = true := by
  apply combine (heavy := [5242807, 4194271, 3438223])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch265, branch268, branch271, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch273 : fastAudit 23 ⟨260469992354741146329338659127172575860359168000,130443611851657387329645302406864888061947213147,[524287, 131071, 126943, 81919, 9343, 127, 23]⟩ 524288 = true := by
  apply combine (heavy := [655351])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch272, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch274 : fastAudit 24 ⟨496807083806497852953603094343514587136000,248801919276383712221827553242527257135781,[131071, 126943, 81919, 9343, 127, 23]⟩ 131072 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch273, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch275 : fastAudit 25 ⟨3790337248279555152539086107967488000,1898222484579988801655801460601714011,[126943, 81919, 9343, 127, 23]⟩ 126944 = true := by
  apply combine (heavy := [131071])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch274, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch276 : fastAudit 26 ⟨29858341065978345983576113152000,14953345080705425282652855695877,[81919, 9343, 3967, 127, 23]⟩ 81920 = true := by
  apply combine (heavy := [126943])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch275, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch277 : fastAudit 26 ⟨34337092225875097881112530124800,17196374223538080293984027838981,[94207, 9343, 3967, 127]⟩ 94208 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch278 : fastAudit 27 ⟨364481702465555981244825600,182538178941459554958591483,[9343, 3967, 127, 23]⟩ 9344 = true := by
  apply combine (heavy := [81919, 94207])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch276, branch277, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch279 : fastAudit 28 ⟨39007031513865152102400,19537426837360543182981,[3967, 127, 73, 23]⟩ 3968 = true := by
  apply combine (heavy := [8191, 7933, 10159, 9343])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch249, branch261, branch262, branch278, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch280 : fastAudit 25 ⟨212742111659393399026280388624384000,106544613411971859604931963260335951,[20479, 16381, 7873, 73, 23]⟩ 20480 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch281 : fastAudit 26 ⟨10387798420868818311830097100800,5202627736313875658231943125169,[16381, 7873, 73, 23]⟩ 16382 = true := by
  apply combine (heavy := [20479])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch280, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch282 : fastAudit 21 ⟨2059309496410549696594355688197206896543275729773658112000,1031302748570313638809467387753986683362343225419002870637,[655351, 524287, 131071, 94207, 9343, 8191, 7873]⟩ 655352 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch283 : fastAudit 22 ⟨3142295280109848900429625130002207815865787744256000,1573664720997318442803119836170215172270040368320187,[524287, 131071, 94207, 81919, 9343, 8191, 7873]⟩ 524288 = true := by
  apply combine (heavy := [655351])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch282, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch284 : fastAudit 23 ⟨5993452606410692025050401935581603652698112000,3001532979069323562863698386895374427117285701,[131071, 94207, 81919, 9343, 8191, 7873]⟩ 131072 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch283, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch285 : fastAudit 24 ⟨45726414538655792427447524532940701696000,22900054009424842740680229699135387897531,[94207, 81919, 9343, 8191, 7873]⟩ 94208 = true := by
  apply combine (heavy := [131071])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch284, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch286 : fastAudit 25 ⟨485377192368543992309013295398912000,243082297593860782539304188639224133,[81919, 9343, 8191, 7873, 23]⟩ 81920 = true := by
  apply combine (heavy := [94207])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch285, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch287 : fastAudit 22 ⟨6720966543929617997243926251542711566008193332019200,3365877518354079038718194987127037365268304049785481,[524221, 131071, 62983, 9343, 23]⟩ 524222 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch288 : fastAudit 23 ⟨12820840300349123076185139600289021761788313600,6420722402105369755729348856926825451991248061,[262111, 131071, 62983, 9343, 23]⟩ 262112 = true := by
  apply combine (heavy := [524221])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch287, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch289 : fastAudit 24 ⟨48913595334624599698545429435848117452800,24496195894507936544934584420061826676451,[131071, 62983, 9343, 8191, 23]⟩ 131072 = true := by
  apply combine (heavy := [262111])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch288, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch290 : fastAudit 23 ⟨16028006919249788829219366317538711126933504000,8026861416085830677698984903415318310793464093,[524287, 81919, 62983, 9343, 8191, 23]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch291 : fastAudit 24 ⟨30570997084140374811590893397405073408000,15310052349354133666672995713064253568739,[81919, 62983, 9343, 8191, 23]⟩ 81920 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch290, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch292 : fastAudit 24 ⟨35156646646761431033329527407015834419200,17606588235642584386238392889813646845667,[94207, 62983, 9343, 8191]⟩ 94208 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch293 : fastAudit 25 ⟨373181116749760434711802897917542400,186892568871130429652131931701610781,[62983, 9343, 8191, 23]⟩ 62984 = true := by
  apply combine (heavy := [131071, 81919, 94207])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch289, branch291, branch292, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch294 : fastAudit 22 ⟨3583359497692066624828640704549858732002773041152000,1794559015469714550020093109405835273228142965039671,[262111, 186859, 131071, 94207, 7873]⟩ 262112 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch295 : fastAudit 23 ⟨13671100513109154196788551094760479230263296000,6846561248744671341607536919113792527700641961,[186859, 131071, 94207, 8191, 7873]⟩ 186860 = true := by
  apply combine (heavy := [262111])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch294, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch296 : fastAudit 24 ⟨73162263261849267883916039252705122713600,36640254142132149597330269984928703073979,[131071, 94207, 9343, 8191, 7873]⟩ 131072 = true := by
  apply combine (heavy := [186859])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch295, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch297 : fastAudit 25 ⟨558183771223825591155365289708748800,279545087335353736504110520137396549,[94207, 9343, 8191, 7873]⟩ 94208 = true := by
  apply combine (heavy := [131071])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch296, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch298 : fastAudit 26 ⟨5925014555280078031115884953600,2967349425577226071354681925307,[9343, 8191, 7873, 23]⟩ 9344 = true := by
  apply combine (heavy := [81919, 62983, 94207])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch286, branch293, branch297, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch299 : fastAudit 27 ⟨634098304289391912576614400,317601351340814093048772549,[8191, 7873, 73, 23]⟩ 8192 = true := by
  apply combine (heavy := [16381, 9343])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch281, branch298, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch300 : fastAudit 28 ⟨77404578160326161203200,38774429415311206574139,[7873, 73, 23]⟩ 7874 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch299, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch301 : fastAudit 28 ⟨28036303900590578073600,14041140386517496499793,[2851, 127, 73]⟩ 2852 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch302 : fastAudit 25 ⟨703223648785922004605184616955904000,352179170813545864852421809959470781,[131071, 9343, 8191, 7129, 127]⟩ 131072 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch303 : fastAudit 26 ⟨5365170660292984043923832832000,2686934339507182098652042099011,[9343, 8191, 7129, 127]⟩ 9344 = true := by
  apply combine (heavy := [131071])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch302, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch304 : fastAudit 27 ⟨574183503884095038947328000,287587963128243829460777277,[8191, 7129, 127, 73]⟩ 8192 = true := by
  apply combine (heavy := [9343])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch303, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch305 : fastAudit 28 ⟨70090759751476445184000,35110238448082508785347,[7129, 127, 73]⟩ 7130 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch304, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch306 : fastAudit 29 ⟨9830401087163596800,4924987859178357243,[127, 73, 31, 23]⟩ 128 = true := by
  apply combine (heavy := [8191, 5119, 5839, 3967, 7873, 2851, 7129])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch14, branch87, branch106, branch279, branch300, branch301, branch305, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch307 : fastAudit 30 ⟨76800008493465600,38779431962034309,[73, 31, 23]⟩ 74 = true := by
  apply combine (heavy := [127])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch306, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch308 : fastAudit 22 ⟨1310518351115300331008437392935299586161901568000,656308484744798657995547199283777226462142979623,[1048447, 524287, 5113, 733, 61, 37]⟩ 1048448 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch309 : fastAudit 23 ⟨1249960275679194705897133089037605666816000,625981556287345624524222206066474725438809,[524287, 8191, 5113, 733, 61, 37]⟩ 524288 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch308, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch310 : fastAudit 23 ⟨1191368387756732454058204975488967901184000,596638614869157101695490452396653267244377,[499711, 8191, 5113, 733, 37]⟩ 499712 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch311 : fastAudit 24 ⟨2384110022886647617143884828639232000,1193967342862488721872223049716042407,[8191, 5113, 733, 61, 37]⟩ 8192 = true := by
  apply combine (heavy := [524287, 499711])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch309, branch310, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch312 : fastAudit 25 ⟨291029055528155226702134378496000,145765760329933917943135520658777,[5113, 733, 61, 37]⟩ 5114 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch311, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch313 : fastAudit 26 ⟨56908301824042867951140864000,28508852010548389975187858529,[2557, 733, 61, 37]⟩ 2558 = true := by
  apply combine (heavy := [5113])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch312, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch314 : fastAudit 23 ⟨763873934439743742891880230137666469888000,382551773831813007403002980457082884190527,[131071, 16381, 1951, 1279, 733, 37]⟩ 131072 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch315 : fastAudit 24 ⟨5827895617979001944670717087842304000,2918660678806242474712201634664287937,[16381, 1951, 1279, 733, 37]⟩ 16382 = true := by
  apply combine (heavy := [131071])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch314, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch316 : fastAudit 22 ⟨381567997924283267459604247195219792112910336000,191090162338410399800704375554470734284528840003,[524287, 131071, 15607, 8191, 1279, 733, 37]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch317 : fastAudit 15 ⟨647779743898378352619249934118330911095314823198080617130967358665374273774223757720682496000,324408097844921003673402145118705873632880427455469253169706691771494628403915290509256400013,[33554167, 10477567, 2096893, 1048573, 499423, 733, 37]⟩ 33554168 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch318 : fastAudit 16 ⟨19305492655886396963240153477157619020543582639214318088023143910627564175461711872000,9668191072808363970811796493672630097861777568653969361531361865472465115999312112539,[10477567, 4194271, 2096893, 1048573, 499423, 733, 37]⟩ 10477568 = true := by
  apply combine (heavy := [33554167])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch317, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch319 : fastAudit 17 ⟨1842554747044962816107722085617351184983345623642272528130873873653462728704000,922751538864734911340752723764269901386627025974061474532337694950790113391717,[4194271, 2096893, 1048573, 499423, 1279, 733, 37]⟩ 4194272 = true := by
  apply combine (heavy := [10477567])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch318, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch320 : fastAudit 18 ⟨439302636320430057017695105519468261711053938238214528798054554796032000,220002841701152574867182574460322163586145727344289740584797142328378427,[2096893, 1048573, 499423, 131071, 1279, 733, 37]⟩ 2096894 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch319, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch321 : fastAudit 19 ⟨209501594415564190186864527019233333545259769086188681353494528000,104918487353027824913900029453254011333027353968127959120850297239,[1048573, 1048447, 499423, 131071, 1279, 733, 37]⟩ 1048574 = true := by
  apply combine (heavy := [2096893])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch320, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch322 : fastAudit 20 ⟨199796670922189745489459520281099220031452018728471887872000,100058352974020716644334757287526964105529470974484331678243,[1048447, 524287, 499423, 131071, 1279, 733, 37]⟩ 1048448 = true := by
  apply combine (heavy := [1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch321, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch323 : fastAudit 15 ⟨10208972171859799607863074235205973014210306110589269746015941590974420114145722818912845824000,5112653267866119413393952195490596261854109131092008847400307899051516030740709731288143335031,[83820511, 63926143, 4194271, 1048573, 867871, 8191]⟩ 83820512 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch324 : fastAudit 16 ⟨121795631263380968227241015125342744437188669410528889945410278464708257975633969152000,60995252914481986555700575429450630071368917460930402194760037898737172226744236041321,[63926143, 4194271, 2619391, 1048573, 867871, 8191]⟩ 63926144 = true := by
  apply combine (heavy := [83820511])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch323, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch325 : fastAudit 17 ⟨1905255403225650028683741899485486633406023510670828040956299170253539115008000,954151933028119443334796147946085689408305416782776996177605113744108919988247,[4194271, 2619391, 1048573, 867871, 499423, 8191]⟩ 4194272 = true := by
  apply combine (heavy := [63926143])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch324, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch326 : fastAudit 18 ⟨454251751728464445959571029128651320993493867510459035788880447012864000,227489337963169152239995018907000928029759025294926578701663558159238857,[2619391, 1048573, 867871, 499423, 131071, 8191]⟩ 2619392 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch325, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch327 : fastAudit 19 ⟨173418774940316090894211721318783641773928403045614797551828992000,86848178818347147195663044924183112803609321897695524914632278327,[1048573, 867871, 499423, 131071, 8191, 1279]⟩ 1048574 = true := by
  apply combine (heavy := [2619391])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch326, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch328 : fastAudit 17 ⟨3809613260447575007599189214292567082019399932047029532868552985049330352128000,1907854466078014878688578794652564289962623645065217592366985634976102875593143,[10477567, 2096893, 867871, 524287, 499423, 131071]⟩ 10477568 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch329 : fastAudit 18 ⟨363597092421406857736374434820424652173042440005832415773255108919296000,182089455126177182039358831554364127660803662249567823557414200737261129,[2096893, 867871, 524287, 499423, 131071, 1279]⟩ 2096894 = true := by
  apply combine (heavy := [10477567])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch328, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch330 : fastAudit 15 ⟨10207745429165765295787254362356144625751513027249482331882081693017325262533550133842280448000,5112038914538548389682596249861029398002957501448180908749615540202603755658408995501371878909,[83820511, 63926143, 4194271, 1048447, 867871, 524287]⟩ 83820512 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch331 : fastAudit 16 ⟨121780995911427566748664746432903495337173710263777466926974649033607970117547720704000,60987923523140396861605821633096813237072218534293842574517537124088920856834301517219,[63926143, 4194271, 2619391, 1048447, 867871, 524287]⟩ 63926144 = true := by
  apply combine (heavy := [83820511])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch330, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch332 : fastAudit 17 ⟨1905026461652803065185110280277557415901289310736112394437159373066643439616000,954037278975839303516337934436257373404683879243173525650022982367150179181533,[4194271, 2619391, 1048447, 867871, 524287, 499423]⟩ 4194272 = true := by
  apply combine (heavy := [63926143])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch331, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch333 : fastAudit 18 ⟨454197167387523523792713081144369610721786596276090915047273847062528000,227462002091862758395043604582597875388758589810523336629898969896592323,[2619391, 1048447, 867871, 524287, 499423, 131071]⟩ 2619392 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch332, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch334 : fastAudit 19 ⟨173397936386582658797428212785398142287136326397916354271248384000,86837742853916333374835450141883313865229967504096691417928430653,[1048447, 867871, 524287, 499423, 131071, 1279]⟩ 1048448 = true := by
  apply combine (heavy := [2096893, 2619391])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch329, branch333, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch335 : fastAudit 20 ⟨165385347090730926853242328456345133270449584908280004608000,82825114530268419266625256347610622058368203165345211935299,[867871, 524287, 499423, 131071, 8191, 1279]⟩ 867872 = true := by
  apply combine (heavy := [1048573, 1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch327, branch334, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch336 : fastAudit 21 ⟨190564215795337246567745391551225449456198131646464000,95434822145535937099667181352540437528582246860818269,[524287, 499423, 131071, 8191, 1279, 733, 37]⟩ 524288 = true := by
  apply combine (heavy := [1048447, 867871])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch322, branch335, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch337 : fastAudit 22 ⟨363472396460222714553347380735827349579235328000,182027824732514704922432143754356750269570381987,[499423, 131071, 8191, 1279, 733, 37]⟩ 499424 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch336, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch338 : fastAudit 21 ⟨100013551071929735800371788440833450150299153989632000,50086833540683088302162424580957878634052138782026333,[524287, 262111, 131071, 15607, 1279, 733, 37]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch339 : fastAudit 22 ⟨190760709899768325424903466111819172192190464000,95533235690915640292745051052110539902862628259,[262111, 131071, 15607, 1279, 733, 37]⟩ 262112 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch338, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch340 : fastAudit 22 ⟨157905665156623634289122418032555480680759296000,79079319632334750267619502774104358501186122923,[216967, 131071, 15607, 8191, 1279]⟩ 216968 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch341 : fastAudit 23 ⟨727783199165884528083046430960120758272000,364476255063372541758053080763915058516669,[131071, 15607, 8191, 1279, 733, 37]⟩ 131072 = true := by
  apply combine (heavy := [524287, 499423, 262111, 216967])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch316, branch337, branch339, branch340, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch342 : fastAudit 23 ⟨1455388716886660197638728836912682893312000,728866306741503767368411403377639141403229,[262111, 15607, 1279, 733, 37]⟩ 262112 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch343 : fastAudit 24 ⟨5552545159651828980125781486206976000,2780754362623101538540585490031471939,[15607, 8191, 1279, 733, 37]⟩ 15608 = true := by
  apply combine (heavy := [131071, 262111])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch341, branch342, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch344 : fastAudit 24 ⟨14560133796401208130355457756758016000,7292108271870037590046167895849173579,[40927, 8191, 1951, 733, 37]⟩ 40928 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch345 : fastAudit 25 ⟨355749946159138197086480105472000,178173535120337126836713365158677,[8191, 1951, 1279, 733, 37]⟩ 8192 = true := by
  apply combine (heavy := [16381, 15607, 40927])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch315, branch343, branch344, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch346 : fastAudit 26 ⟨43426507099504174449033216000,21752354428071923676805440747,[1951, 1279, 733, 37]⟩ 1952 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch345, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch347 : fastAudit 27 ⟨22247186014090253303808000,11149335944680637456076597,[1279, 733, 61, 37]⟩ 1280 = true := by
  apply combine (heavy := [2557, 1951])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch313, branch346, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch348 : fastAudit 25 ⟨13810096270571135257389916225536000,6916182334545443058067044338122497,[131071, 8191, 739, 733, 61]⟩ 131072 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch349 : fastAudit 26 ⟨105362672962731439646834688000,52766686258176431537617355007,[8191, 739, 733, 61]⟩ 8192 = true := by
  apply combine (heavy := [131071])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch348, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch350 : fastAudit 27 ⟨12861654414395927691264000,6442032262016412103237377,[739, 733, 61]⟩ 740 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch349, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch351 : fastAudit 28 ⟨17380614073508010393600,8717229041970787690443,[733, 61, 37]⟩ 734 = true := by
  apply combine (heavy := [1279, 739])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch347, branch350, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch352 : fastAudit 28 ⟨11555503634702873395200,5791665134297099052177,[487, 367, 37]⟩ 488 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch353 : fastAudit 29 ⟨23679310726850150400,11892536210055644871,[367, 61, 37]⟩ 368 = true := by
  apply combine (heavy := [733, 487])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch351, branch352, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch354 : fastAudit 30 ⟨64345953062092800,32404730817590313,[61, 37, 23]⟩ 62 = true := by
  apply combine (heavy := [367])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch353, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch355 : fastAudit 31 ⟨1037837952614400,531225095370333,[37, 31, 23]⟩ 38 = true := by
  apply combine (heavy := [73, 61])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch307, branch354, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch356 : fastAudit 32 ⟨27311525068800,14357435010009,[31, 23, 19]⟩ 32 = true := by
  apply combine (heavy := [37])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch355, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch357 : fastAudit 33 ⟨853485158400,463143064839,[23, 19]⟩ 24 = true := by
  apply combine (heavy := [31])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch356, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch358 : fastAudit 27 ⟨108561444582025951444992000,54368212971501298737533211,[9343, 1951, 29]⟩ 9344 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch359 : fastAudit 28 ⟨11618305284891475968000,5819138710425056056677,[1951, 73, 29]⟩ 1952 = true := by
  apply combine (heavy := [9343])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch358, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch360 : fastAudit 29 ⟨5952000658243584000,2982644136558204027,[73, 61, 29]⟩ 74 = true := by
  apply combine (heavy := [1951])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch359, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch361 : fastAudit 30 ⟨80432441327616000,40858138856961699,[61, 37, 29]⟩ 62 = true := by
  apply combine (heavy := [73])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch360, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch362 : fastAudit 31 ⟨1297297440768000,669805555032159,[37, 31, 29]⟩ 38 = true := by
  apply combine (heavy := [61])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch361, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch363 : fastAudit 32 ⟨34139406336000,18102852838707,[31, 29, 19]⟩ 32 = true := by
  apply combine (heavy := [37])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch362, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch364 : fastAudit 33 ⟨1066856448000,583962994797,[29, 19]⟩ 30 = true := by
  apply combine (heavy := [31])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch363, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch365 : fastAudit 34 ⟨35561881600,20136654993,[19, 3]⟩ 20 = true := by
  apply combine (heavy := [31, 23, 29])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch9, branch357, branch364, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch366 : fastAudit 23 ⟨264937509633593531398088823096576697171968000,132681354839342681437390744375047387779854371,[524287, 131071, 12703, 8191, 1951, 127, 43]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch367 : fastAudit 22 ⟨69443300525080467701815857599489911249138876416000,34777242598294949574235925398888045858365409037181,[524287, 262111, 131071, 12703, 1951, 127, 43]⟩ 524288 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch368 : fastAudit 23 ⟨132452584314499793437606539916019270418432000,66332452641959364955140839652495762546783363,[262111, 131071, 12703, 1951, 127, 43]⟩ 262112 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch367, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch369 : fastAudit 24 ⟨505328196780383169933488508408692736000,253070083445408109370231847013272096733,[131071, 12703, 8191, 1951, 127, 43]⟩ 131072 = true := by
  apply combine (heavy := [524287, 262111])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch366, branch368, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch370 : fastAudit 25 ⟨3855348181002679213970096652288000,1930786241391368871605708715225123,[12703, 8191, 1951, 127, 43]⟩ 12704 = true := by
  apply combine (heavy := [131071])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch369, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch371 : fastAudit 26 ⟨303475140192276386490089472000,151994508493377066173794278141,[8191, 1951, 397, 127, 43]⟩ 8192 = true := by
  apply combine (heavy := [12703])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch370, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch372 : fastAudit 27 ⟨37045305199252488585216000,18556282321252236134024451,[1951, 397, 127, 43]⟩ 1952 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch371, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch373 : fastAudit 28 ⟨18978127663551479808000,9511164695670033897501,[397, 127, 61, 43]⟩ 398 = true := by
  apply combine (heavy := [1951])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch372, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch374 : fastAudit 29 ⟨47683737848119296000,23957593691864065233,[199, 127, 61, 43]⟩ 200 = true := by
  apply combine (heavy := [397])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch373, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch375 : fastAudit 30 ⟨238418689240596480,120389918049568167,[127, 61, 43]⟩ 128 = true := by
  apply combine (heavy := [199])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch374, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch376 : fastAudit 31 ⟨1862646009692160,947952110626521,[61, 43]⟩ 62 = true := by
  apply combine (heavy := [127])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch375, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch377 : fastAudit 32 ⟨30042677575680,15540198534861,[43, 31]⟩ 44 = true := by
  apply combine (heavy := [61])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch376, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch378 : fastAudit 33 ⟨682788126720,361399965927,[31, 11]⟩ 32 = true := by
  apply combine (heavy := [43])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch377, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch379 : fastAudit 21 ⟨267035213951391494789014406264371537913303037133964967936000,133731265272558080376516461158602486572120956670904194929527,[4194271, 524287, 40903, 16381, 1213, 31, 11]⟩ 4194272 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch380 : fastAudit 22 ⟨63666642018302936669108347351905536387078147801088000,31884269107207922515382640072280137972038753974386537,[524287, 131071, 40903, 16381, 1213, 31, 11]⟩ 524288 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch379, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch381 : fastAudit 23 ⟨121434482609372971857277579025088379644542976000,60814533084375394612841134859876628587088281751,[131071, 40903, 16381, 1213, 31, 11]⟩ 131072 = true := by
  apply combine (heavy := [524287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch380, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch382 : fastAudit 24 ⟨926471577525123381479473716927248990208000,463981606033183500643476702396995739615081,[40903, 16381, 1213, 31, 11]⟩ 40904 = true := by
  apply combine (heavy := [131071])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch381, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch383 : fastAudit 25 ⟨22649901660598557145498575125348352000,11343461507302239460271293117790766927,[16381, 5113, 1213, 31, 11]⟩ 16382 = true := by
  apply combine (heavy := [40903])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch382, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch384 : fastAudit 26 ⟨1382609062422082599529884942336000,692476741792457082001788237457467,[8191, 5113, 1213, 31, 11]⟩ 8192 = true := by
  apply combine (heavy := [16381])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch383, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch385 : fastAudit 27 ⟨168775520315195629825425408000,84541172236901120986666858437,[5113, 1213, 31, 11]⟩ 5114 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch384, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch386 : fastAudit 26 ⟨1072779186486277621223031570432000,537268772675665410581086238606253,[8191, 3967, 2557, 1213, 11]⟩ 8192 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch387 : fastAudit 27 ⟨130954490537875686184452096000,65592573883001515148466150483,[3967, 2557, 1213, 11]⟩ 3968 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch386, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch388 : fastAudit 28 ⟨33002643784746896719872000,16534553537434211028098349,[2557, 1213, 31, 11]⟩ 2558 = true := by
  apply combine (heavy := [5113, 3967])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch385, branch387, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch389 : fastAudit 29 ⟨12901737210612547584000,6466387773732581551857,[1279, 1213, 31, 11]⟩ 1280 = true := by
  apply combine (heavy := [2557])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch388, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch390 : fastAudit 30 ⟨10079482195791052800,5055815303934778383,[1213, 31, 11]⟩ 1214 = true := by
  apply combine (heavy := [1279])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch389, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch391 : fastAudit 28 ⟨26967563949315421372416000,13508443986477578836640943,[2557, 991, 607, 11]⟩ 2558 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch392 : fastAudit 29 ⟨10542440949693284352000,5282926862134367945499,[1279, 991, 607, 11]⟩ 1280 = true := by
  apply combine (heavy := [2557])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch391, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch393 : fastAudit 29 ⟨9998846338224724377600,5010312966199365377553,[1213, 991, 11]⟩ 1214 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch394 : fastAudit 30 ⟨8236281991947878400,4130513574772766181,[991, 607, 11]⟩ 992 = true := by
  apply combine (heavy := [1279, 1213])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch392, branch393, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch395 : fastAudit 31 ⟨8302703620915200,4168025807036091,[607, 31, 11]⟩ 608 = true := by
  apply combine (heavy := [1213, 991])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch390, branch394, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch396 : fastAudit 22 ⟨122631844218815883030632364188688136998397225458903025226612736000,61414029198664175527729610079290995043189856043667284022404861119,[7192573, 2096893, 1048573, 131071, 607, 31]⟩ 7192574 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch397 : fastAudit 23 ⟨17049785545316027757327538679294524741545547596577112064000,8538534012607751847319396004641314734405873397971391325803,[3596287, 2096893, 1048573, 131071, 607, 31]⟩ 3596288 = true := by
  apply combine (heavy := [7192573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch396, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch398 : fastAudit 24 ⟨4740939976252187743953637383684100033575049494528000,2374263792797335654056363133598991052273045337586069,[2096893, 1048573, 131071, 607, 439, 31]⟩ 2096894 = true := by
  apply combine (heavy := [3596287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch397, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch399 : fastAudit 25 ⟨2260934494663148325072052942916570906099712000,1132277036929083007123569554383075842340570233,[1048573, 1048447, 131071, 607, 439, 31]⟩ 1048574 = true := by
  apply combine (heavy := [2096893])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch398, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch400 : fastAudit 26 ⟨2156199271260920378601846834764709888000,1079826618584574471327765977555283077421,[1048447, 524287, 131071, 607, 439, 31]⟩ 1048448 = true := by
  apply combine (heavy := [1048573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch399, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch401 : fastAudit 27 ⟨2056562911332674942965074886656000,1029929618363707914017366617058643,[524287, 131071, 8191, 607, 439, 31]⟩ 524288 = true := by
  apply combine (heavy := [1048447])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch400, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch402 : fastAudit 24 ⟨108073474257260849484297059356679676062337425473536000,54123203583393020467013842478419752473223564748044519,[7192573, 4194271, 253951, 8191, 607]⟩ 7192574 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch403 : fastAudit 25 ⟨15025702100146741553760456181150124567691264000,7524873725076272492057271087609364892538951603,[4194271, 3596287, 253951, 8191, 607]⟩ 4194272 = true := by
  apply combine (heavy := [7192573])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch402, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch404 : fastAudit 26 ⟨3582433876521775782247898128960192512000,1794083816967542748682016752758552056493,[3596287, 253951, 131071, 8191, 607]⟩ 3596288 = true := by
  apply combine (heavy := [4194271])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch403, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch405 : fastAudit 27 ⟨996147660176764425498708148224000,498871145981269778713994948889939,[253951, 131071, 8191, 607, 439]⟩ 253952 = true := by
  apply combine (heavy := [3596287])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch404, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch406 : fastAudit 28 ⟨3922582457223272214822912000,1964438596348389172375753389,[131071, 8191, 607, 439, 31]⟩ 131072 = true := by
  apply combine (heavy := [524287, 253951])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch401, branch405, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch407 : fastAudit 28 ⟨7600003510870089916219392000,3806113831291969838591259309,[253951, 8191, 607, 439]⟩ 253952 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch408 : fastAudit 29 ⟨29926929147516420096000,14987591430204920786259,[8191, 607, 439, 31]⟩ 8192 = true := by
  apply combine (heavy := [131071, 253951])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch406, branch407, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch409 : fastAudit 30 ⟨3653189593202688000,1829763329288843949,[607, 439, 31]⟩ 608 = true := by
  apply combine (heavy := [8191])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch408, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch410 : fastAudit 31 ⟨6008535515136000,3014437115797107,[439, 31, 19]⟩ 440 = true := by
  apply combine (heavy := [607])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch409, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch411 : fastAudit 32 ⟨13655762534400,6866599352613,[31, 19, 11]⟩ 32 = true := by
  apply combine (heavy := [607, 439])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch395, branch410, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch412 : fastAudit 31 ⟨2075675905228800,1040843559933177,[127, 37, 11]⟩ 128 = true := by
  apply combine (heavy := [])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch413 : fastAudit 32 ⟨16216218009600,8195618582151,[37, 11]⟩ 38 = true := by
  apply combine (heavy := [127])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch412, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch414 : fastAudit 33 ⟨426742579200,221503204923,[19, 11]⟩ 20 = true := by
  apply combine (heavy := [31, 37])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch411, branch413, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch415 : fastAudit 34 ⟨21337128960,11658063417,[11]⟩ 12 = true := by
  apply combine (heavy := [31, 19])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch378, branch414, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem branch416 : fastAudit 35 ⟨1778094080,1059823947,[3]⟩ 4 = true := by
  apply combine (heavy := [19, 11])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch365, branch415, True.intro⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem branch417 : fastAudit 36 ⟨444523520,353274649,[]⟩ 3 = true := by
  apply combine (heavy := [3])
  · rw [← fusedCut_eq]
    decide +kernel
  · exact ⟨branch416, True.intro⟩

end Seed13Certificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3.H2 := by
  refine ⟨127, fun n hn hS he ha4 ha _ _ _ _ h3 _ => ?_⟩
  have := Seed13Certificate.fixed_core hn hS he ha4 h3 Seed13Certificate.branch417
  omega
