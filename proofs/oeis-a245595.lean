import OMAStatements.S_oeis_a245595

namespace Proof_S_oeis_a245595

open Finset
open scoped BigOperators

private abbrev Partitions (m : ℕ) := Finpartition (univ : Finset (Fin m))

private noncomputable def partitionOf {m k : ℕ} (f : Fin m → Fin k) : Partitions m := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker f)

private lemma mem_partitionOf {m k : ℕ} (f : Fin m → Fin k) (a b : Fin m) :
    a ∈ (partitionOf f).part b ↔ f a = f b := by
  classical
  unfold partitionOf
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

private def block {m : ℕ} (P : Partitions m) (a : Fin m) : P.parts :=
  ⟨P.part a, P.part_mem.2 (mem_univ _)⟩

private lemma block_surjective {m : ℕ} (P : Partitions m) :
    Function.Surjective (block P) := by
  intro t
  obtain ⟨x, _, hx⟩ := P.part_surjOn t.2
  exact ⟨x, Subtype.ext hx⟩

private noncomputable def labeledPartition {m k : ℕ} (f : Fin m → Fin k) :
    Σ P : Partitions m, P.parts ↪ Fin k := by
  let P := partitionOf f
  let s := (block_surjective P).hasRightInverse.choose
  have hs : Function.RightInverse s (block P) :=
    (block_surjective P).hasRightInverse.choose_spec
  refine ⟨P, ⟨f ∘ s, ?_⟩⟩
  intro a b h
  have he : f (s a) = f (s b) := h
  have hm : s a ∈ P.part (s b) := (mem_partitionOf _ _ _).2 he
  have hb : P.part (s a) = P.part (s b) :=
    (P.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).1 hm
  exact (hs a).symm.trans <| (Subtype.ext hb : block P (s a) = block P (s b)).trans (hs b)

private def unlabel {m k : ℕ} (q : Σ P : Partitions m, P.parts ↪ Fin k)
    (a : Fin m) : Fin k :=
  q.2 (block q.1 a)

private lemma unlabel_labeledPartition {m k : ℕ} (f : Fin m → Fin k) :
    unlabel (labeledPartition f) = f := by
  funext a
  let P := partitionOf f
  let s := (block_surjective P).hasRightInverse.choose
  have hs : Function.RightInverse s (block P) :=
    (block_surjective P).hasRightInverse.choose_spec
  change f (s (block P a)) = f a
  apply (mem_partitionOf _ _ _).1
  have h := congrArg Subtype.val (hs (block P a))
  change P.part (s (block P a)) = P.part a at h
  rw [← h]
  exact P.mem_part (mem_univ _)

private lemma partitionOf_unlabel {m k : ℕ} (q : Σ P : Partitions m, P.parts ↪ Fin k) :
    partitionOf (unlabel q) = q.1 := by
  have hpart (b : Fin m) : (partitionOf (unlabel q)).part b = q.1.part b := by
    ext a
    rw [mem_partitionOf, q.1.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)]
    exact ⟨fun h ↦ congrArg Subtype.val (q.2.injective h),
      fun h ↦ congrArg q.2 (Subtype.ext h)⟩
  ext t
  constructor
  · intro ht
    obtain ⟨x, _, hx⟩ := (partitionOf (unlabel q)).part_surjOn ht
    rw [← hx, hpart]
    simp
  · intro ht
    obtain ⟨x, _, hx⟩ := q.1.part_surjOn ht
    rw [← hx, ← hpart]
    simp

private noncomputable def equivLabeled (m k : ℕ) :
    (Fin m → Fin k) ≃ Σ P : Partitions m, P.parts ↪ Fin k := by
  apply Equiv.ofBijective labeledPartition
  constructor
  · intro f g h
    simpa only [unlabel_labeledPartition] using congrArg unlabel h
  · intro q
    refine ⟨unlabel q, ?_⟩
    generalize hd : labeledPartition (unlabel q) = d
    have hp : d.1 = q.1 := hd ▸ partitionOf_unlabel q
    have he : unlabel d = unlabel q := hd ▸ unlabel_labeledPartition (unlabel q)
    rcases q with ⟨P, f⟩
    rcases d with ⟨Q, g⟩
    change Q = P at hp
    subst Q
    congr 1
    ext t
    obtain ⟨x, rfl⟩ := block_surjective P t
    exact congrArg Fin.val (congrFun he x)

private lemma pow_eq_sum_descFactorial (m k : ℕ) :
    k ^ m = ∑ P : Partitions m, k.descFactorial P.parts.card := by
  classical
  have h := Fintype.card_congr (equivLabeled m k)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_sigma] at h
  simpa only [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin] using h

open Nat in
private noncomputable def invFact {K : Type*} [Field K] (i : ℕ) : K :=
  ((i.factorial : ℕ) : K)⁻¹

private noncomputable def alternatingInvFact {K : Type*} [Field K] (n : ℕ) : K :=
  ∑ i ∈ range (n + 1), (-1 : K) ^ i * invFact i

private lemma sum_diagonal {K : Type*} [Field K] (n : ℕ) (hn : 0 < n)
    (hf : ∀ i ≤ n, (i.factorial : K) ≠ 0) :
    ∑ a ∈ range (n + 1), invFact a * ((-1 : K) ^ (n - a) * invFact (n - a)) = 0 := by
  have hab : (0 : K) ^ n = ∑ a ∈ range (n + 1), (-1 : K) ^ (n - a) * (n.choose a : K) := by
    simpa only [add_neg_cancel, one_pow, one_mul] using add_pow (1 : K) (-1) n
  calc
    _ = ∑ a ∈ range (n + 1), (-1 : K) ^ (n - a) * (n.choose a : K) * invFact n := by
      apply sum_congr rfl
      intro a ha
      have ha' : a ≤ n := by simpa using mem_range.1 ha
      have h := congrArg (fun x : ℕ ↦ (x : K)) (Nat.choose_mul_factorial_mul_factorial ha')
      simp only [Nat.cast_mul] at h
      unfold invFact
      field_simp [hf a ha', hf (n - a) (Nat.sub_le ..), hf n le_rfl]
      linear_combination -h
    _ = 0 := by rw [← sum_mul, ← hab, zero_pow hn.ne', zero_mul]

private lemma sum_triangle {K : Type*} [Field K] (n : ℕ)
    (hf : ∀ i ≤ n, (i.factorial : K) ≠ 0) :
    ∑ a ∈ range (n + 1), invFact a * (alternatingInvFact (n - a) : K) = 1 := by
  induction n with
  | zero => simp [invFact, alternatingInvFact]
  | succ n ih =>
    have hf' : ∀ i ≤ n, (i.factorial : K) ≠ 0 := fun i hi ↦ hf i (by omega)
    have h (a : ℕ) (ha : a ∈ range (n + 1)) :
        (alternatingInvFact (n + 1 - a) : K) =
          alternatingInvFact (n - a) + (-1 : K) ^ (n + 1 - a) * invFact (n + 1 - a) := by
      have ha' := mem_range.1 ha
      unfold alternatingInvFact
      nth_rewrite 1 [sum_range_succ]
      rw [show n + 1 - a = n - a + 1 by omega]
    have hdiag := sum_diagonal (K := K) (n + 1) (by omega) hf
    rw [sum_range_succ] at hdiag ⊢
    simp only [Nat.sub_self, pow_zero, one_mul] at hdiag
    have hzero : (alternatingInvFact 0 : K) = invFact 0 := by simp [alternatingInvFact]
    rw [Nat.sub_self, hzero]
    calc
      _ = (∑ a ∈ range (n + 1), invFact a * (alternatingInvFact (n - a) : K)) +
          ((∑ a ∈ range (n + 1), invFact a * ((-1 : K) ^ (n + 1 - a) * invFact (n + 1 - a))) +
            invFact (n + 1) * invFact 0) := by
        rw [← add_assoc, ← sum_add_distrib]
        congr 1
        apply sum_congr rfl
        intro a ha
        rw [h a ha, mul_add]
      _ = 1 := by rw [ih hf', hdiag, add_zero]

private lemma sum_weighted_descFactorial {K : Type*} [Field K] (m r : ℕ) (hr : r ≤ m)
    (hf : ∀ i ≤ m, (i.factorial : K) ≠ 0) :
    ∑ j ∈ range (m + 1), (j.descFactorial r : K) * invFact j *
      alternatingInvFact (m - j) = 1 := by
  rw [show m + 1 = r + (m - r + 1) by omega, sum_range_add]
  rw [show (∑ j ∈ range r, (j.descFactorial r : K) * invFact j *
      alternatingInvFact (m - j)) = 0 by
    apply sum_eq_zero
    intro j hj
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (mem_range.1 hj)]
    simp, zero_add]
  rw [← sum_triangle (m - r) (fun i hi ↦ hf i (by omega))]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.1 hj
  have h := congrArg (fun x : ℕ ↦ (x : K))
    (Nat.factorial_mul_descFactorial (n := r + j) (k := r) (by omega))
  simp only [Nat.cast_mul, Nat.add_sub_cancel_left] at h
  rw [show m - (r + j) = m - r - j by omega]
  congr 1
  unfold invFact
  field_simp [hf (r + j) (by omega), hf j (by omega)]
  rw [mul_comm]
  exact h

private lemma cast_bell_eq_sum {K : Type*} [Field K] (m : ℕ)
    (hf : ∀ i ≤ m, (i.factorial : K) ≠ 0) :
    (OMA.S_oeis_a245595.bell m : K) =
      ∑ j ∈ range (m + 1), (j : K) ^ m * invFact j * alternatingInvFact (m - j) := by
  classical
  have hc (j : ℕ) : (j : K) ^ m = ∑ P : Partitions m, (j.descFactorial P.parts.card : K) := by
    have h := congrArg (fun x : ℕ ↦ (x : K)) (pow_eq_sum_descFactorial m j)
    simpa only [Nat.cast_pow, Nat.cast_sum] using h
  symm
  calc
    _ = ∑ j ∈ range (m + 1), ∑ P : Partitions m,
        (j.descFactorial P.parts.card : K) * invFact j * alternatingInvFact (m - j) := by
      apply sum_congr rfl
      intro j _
      rw [hc, sum_mul, sum_mul]
    _ = ∑ P : Partitions m, (1 : K) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro P _
      exact sum_weighted_descFactorial (K := K) m P.parts.card
        (by simpa using P.card_parts_le_card) hf
    _ = _ := by simp [OMA.S_oeis_a245595.bell, Partitions]

end Proof_S_oeis_a245595

namespace Proof_S_oeis_a245595

open Finset

private abbrev p : ℕ := 367597
private abbrev m : ℕ := 62700
private abbrev R := ZMod p

private lemma primeP : Nat.Prime p := by norm_num [p]

private local instance : Fact (Nat.Prime p) := ⟨primeP⟩

private def fastPowNat (x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    let v := fastPowNat x fuel (n / 2)
    if n % 2 = 0 then (v * v) % p else ((v * v) % p * x) % p

private def fastPow (x : R) (fuel n : ℕ) : R :=
  (fastPowNat x.val fuel n : R)

private lemma fastPowNat_eq (x fuel n : ℕ) (hn : n < 2 ^ fuel) :
    (fastPowNat x fuel n : R) = (x : R) ^ n := by
  induction fuel generalizing n with
  | zero =>
    have hn' : n = 0 := by simpa using hn
    simp [hn', fastPowNat]
  | succ fuel ih =>
    have h := ih (n / 2) (by rw [pow_succ] at hn; omega)
    rw [fastPowNat]
    split <;> rename_i he
    · rw [ZMod.natCast_mod, Nat.cast_mul, h, ← pow_add]
      congr 1
      omega
    · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, h,
        ← pow_add, ← pow_succ]
      congr 1
      omega

private lemma fastPow_eq (x : R) (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    fastPow x fuel n = x ^ n := by
  rw [fastPow, fastPowNat_eq _ _ _ hn, ZMod.natCast_zmod_val]

private def sign (k : ℕ) : R := if k % 2 = 0 then 1 else -1

private lemma sign_eq (k : ℕ) : sign k = (-1 : R) ^ k := by
  have h : k % 2 + 2 * (k / 2) = k := Nat.mod_add_div k 2
  rw [← h, pow_add, pow_mul]
  norm_num [sign, show (k % 2 + 2 * (k / 2)) % 2 = k % 2 by omega]
  split <;> rename_i h
  · simp [h]
  · rw [show k % 2 = 1 by omega, pow_one]

private lemma fact_ne (j : ℕ) (hj : j ≤ m) : (j.factorial : R) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  have hp : m < p := by decide
  exact fun h ↦ (not_le_of_gt (hj.trans_lt hp)) ((primeP.dvd_factorial).1 h)

private lemma invPow_eq (x : R) (hx : x ≠ 0) : fastPow x 19 (p - 2) = x⁻¹ := by
  rw [fastPow_eq x 19 _ (by decide)]
  rw [← one_div]
  apply (eq_div_iff hx).2
  rw [← pow_succ]
  exact ZMod.pow_card_sub_one_eq_one hx

private lemma invFact_pred (k : ℕ) (hk : 0 < k) (hkm : k ≤ m) :
    (invFact (k - 1) : R) = invFact k * (k : R) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hj : j ≤ m := by omega
  have hkn : (j + 1 : R) ≠ 0 := by
    intro hz
    have h := fact_ne (j + 1) hkm
    simp [Nat.factorial_succ, hz] at h
  simp [invFact, Nat.factorial_succ, mul_inv_rev, hkn]

private lemma alt_pred (k : ℕ) (hk : 0 < k) :
    (alternatingInvFact k : R) =
      alternatingInvFact (k - 1) + sign k * invFact k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [alternatingInvFact, sum_range_succ, sign_eq]

private def facRun (j : ℕ) : ℕ → R → R
  | 0, a => a
  | len + 1, a => facRun (j + 1) len ((j : R) * a)

private lemma facRun_correct (j len : ℕ) (hj : 0 < j) :
    facRun j len ((j - 1).factorial : R) = ((j + len - 1).factorial : R) := by
  induction len generalizing j with
  | zero => rfl
  | succ len ih =>
    rw [facRun, show (j : R) * ((j - 1).factorial : R) =
      (((j + 1 - 1).factorial : ℕ) : R) by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        simp [Nat.factorial_succ]]
    rw [ih (j + 1) (by omega)]
    congr 2
    omega

private def prepRun (k : ℕ) : ℕ → R × R → R × R
  | 0, a => a
  | len + 1, (r, t) => prepRun (k - 1) len (r * (k : R), t + sign k * r)

private lemma prepRun_correct (k len : ℕ) (h : len ≤ k) (hk : k ≤ m) (t : R) :
    prepRun k len (invFact k, t) =
      (invFact (k - len), t + alternatingInvFact k - alternatingInvFact (k - len)) := by
  induction len generalizing k t with
  | zero => simp [prepRun]
  | succ len ih =>
    rw [prepRun, ← invFact_pred k (by omega) hk, ih _ (by omega) (by omega)]
    rw [show k - 1 - len = k - (len + 1) by omega, alt_pred k (by omega)]
    ring_nf

private noncomputable def term (j : ℕ) : R :=
  (j : R) ^ m * invFact j * alternatingInvFact (m - j)

private def bellRun (j : ℕ) : ℕ → R × R × R × R → R × R × R × R
  | 0, a => a
  | len + 1, (f, r, s, a) =>
    let k := m + 1 - j
    let f' := (j : R) * f
    let s' := s - sign k * r
    let a' := a + fastPow (j : R) 16 m * fastPow f' 19 (p - 2) * s'
    bellRun (j + 1) len (f', r * (k : R), s', a')

private lemma bellRun_correct (j len : ℕ) (hj : 0 < j) (hjm : j + len ≤ m + 1) (a : R) :
    bellRun j len (((j - 1).factorial : R), invFact (m + 1 - j),
        alternatingInvFact (m + 1 - j), a) =
      (((j + len - 1).factorial : R), invFact (m + 1 - (j + len)),
        alternatingInvFact (m + 1 - (j + len)), a + ∑ i ∈ range len, term (j + i)) := by
  induction len generalizing j a with
  | zero => simp [bellRun]
  | succ len ih =>
    have hcast : (j : R) * ((j - 1).factorial : R) = (j.factorial : R) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      simp [Nat.factorial_succ]
    have hk : 0 < m + 1 - j := by omega
    have hkm : m + 1 - j ≤ m := by omega
    rw [bellRun]
    rw [hcast, fastPow_eq (j : R) 16 _ (by decide),
      invPow_eq _ (fact_ne j (by omega)),
      ← invFact_pred _ hk hkm]
    have hs : (alternatingInvFact (m + 1 - j) : R) -
        sign (m + 1 - j) * invFact (m + 1 - j) =
          alternatingInvFact (m - j) := by
      rw [alt_pred (m + 1 - j) hk, add_sub_cancel_right]
      congr 1
      omega
    rw [hs]
    change bellRun (j + 1) len ((j.factorial : R), invFact (m + 1 - j - 1),
      alternatingInvFact (m - j), a + term j) = _
    rw [show m + 1 - j - 1 = m + 1 - (j + 1) by omega,
      show m - j = m + 1 - (j + 1) by omega]
    have hh := ih (j + 1) (by omega) (by omega) (a + term j)
    rw [Nat.add_sub_cancel] at hh
    rw [hh]
    rw [show j + 1 + len = j + (len + 1) by omega, sum_range_succ']
    have hsum : (∑ i ∈ range len, term (j + 1 + i)) =
        ∑ i ∈ range len, term (j + (i + 1)) := by
      apply sum_congr rfl
      intro i _
      congr 1
      omega
    rw [hsum]
    let k := j + (len + 1)
    refine congrArg (fun z : R ↦ (((k - 1).factorial : R),
      invFact (m + 1 - k), alternatingInvFact (m + 1 - k), z)) ?_
    rw [Nat.add_zero, add_assoc, add_comm (term j)]


private lemma facRun_append (j a b : ℕ) (x : R) :
    facRun j (a + b) x = facRun (j + a) b (facRun j a x) := by
  induction a generalizing j x with
  | zero => simp [facRun]
  | succ a ih =>
    simp only [Nat.succ_add, facRun, ih]
    rfl

private lemma prepRun_append (j a b : ℕ) (x : R × R) :
    prepRun j (a + b) x = prepRun (j - a) b (prepRun j a x) := by
  induction a generalizing j x with
  | zero => simp [prepRun]
  | succ a ih =>
    rcases x with ⟨x, y⟩
    simp only [Nat.succ_add, prepRun, ih]
    rw [show j - 1 - a = j - a.succ by omega]

private lemma bellRun_append (j a b : ℕ) (x : R × R × R × R) :
    bellRun j (a + b) x = bellRun (j + a) b (bellRun j a x) := by
  induction a generalizing j x with
  | zero => simp [bellRun]
  | succ a ih =>
    rcases x with ⟨x, y, z, w⟩
    rw [Nat.succ_add, bellRun, bellRun, ih]
    congr 1
    omega

private lemma facRun_join {j j' a b c : ℕ} {x y z : R}
    (hj : j + a = j') (hc : a + b = c)
    (h₁ : facRun j a x = y) (h₂ : facRun j' b y = z) :
    facRun j c x = z := by subst hj; subst hc; rw [facRun_append, h₁, h₂]

private lemma prepRun_join {j j' a b c : ℕ} {x y z : R × R}
    (hj : j - a = j') (hc : a + b = c)
    (h₁ : prepRun j a x = y) (h₂ : prepRun j' b y = z) :
    prepRun j c x = z := by subst hj; subst hc; rw [prepRun_append, h₁, h₂]

private lemma bellRun_join {j j' a b c : ℕ} {x y z : R × R × R × R}
    (hj : j + a = j') (hc : a + b = c)
    (h₁ : bellRun j a x = y) (h₂ : bellRun j' b y = z) :
    bellRun j c x = z := by subst hj; subst hc; rw [bellRun_append, h₁, h₂]




private def sift (n : ℕ) : List ℕ → ℕ
  | [] => n
  | q :: qs =>
    if n < q then n else sift n qs - sift (n / q) qs

private def survivors (n : ℕ) (qs : List ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun a ↦ ∀ q ∈ qs, ¬ q ∣ a

private lemma mem_survivors (n : ℕ) (qs : List ℕ) (a : ℕ) :
    a ∈ survivors n qs ↔ 1 ≤ a ∧ a ≤ n ∧ ∀ q ∈ qs, ¬ q ∣ a := by
  simp [survivors, and_assoc]

private lemma card_multiples (n q : ℕ) (qs : List ℕ) (hq : q.Prime)
    (hprime : ∀ p ∈ qs, p.Prime) (hordered : ∀ p ∈ qs, q < p) :
    ((survivors n qs).filter (q ∣ ·)).card = (survivors (n / q) qs).card := by
  symm
  refine card_bij (fun a _ ↦ q * a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha1, ha2, ha3⟩ := (mem_survivors ..).1 ha
    apply mem_filter.2
    refine ⟨(mem_survivors ..).2 ⟨Nat.mul_pos hq.pos ha1, ?_, ?_⟩, dvd_mul_right _ _⟩
    · rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hq.pos).1 ha2
    · intro p hp hd
      obtain hd | hd := (hprime p hp).dvd_mul.1 hd
      · exact (not_le_of_gt (hordered p hp)) (Nat.le_of_dvd hq.pos hd)
      · exact ha3 p hp hd
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hq.pos hab
  · intro a ha
    obtain ⟨ha, ha4⟩ := mem_filter.1 ha
    obtain ⟨ha1, ha2, ha3⟩ := (mem_survivors ..).1 ha
    obtain ⟨b, hb⟩ := ha4
    refine ⟨b, (mem_survivors ..).2 ⟨?_, ?_, ?_⟩, hb.symm⟩
    · by_contra! hz
      have : b = 0 := by omega
      simp [this, hb] at ha1
    · apply (Nat.le_div_iff_mul_le hq.pos).2
      simpa [mul_comm b q, ← hb] using ha2
    · intro p hp hpb
      apply ha3 p hp
      rw [hb]
      exact dvd_mul_of_dvd_right hpb q

private lemma sift_eq_card (n : ℕ) (qs : List ℕ)
    (hprime : ∀ p ∈ qs, p.Prime) (hordered : qs.Pairwise (· < ·)) :
    sift n qs = (survivors n qs).card := by
  induction qs generalizing n with
  | nil => simp [sift, survivors, Nat.card_Icc]
  | cons q qs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hordered
    have hq := hprime q (by simp)
    have hps : ∀ p ∈ qs, p.Prime := fun p hp ↦ hprime p (by simp [hp])
    rw [sift]
    split <;> rename_i h
    · have hset : survivors n (q :: qs) = Icc 1 n := by
        ext a
        simp only [mem_survivors, mem_Icc, and_congr_right_iff, and_iff_left_iff_imp]
        intro ha1 ha2 p hp hd
        have hqp : q ≤ p := by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact le_rfl
          · exact (hhead p hp).le
        exact (not_le_of_gt h) (hqp.trans ((Nat.le_of_dvd ha1 hd).trans ha2))
      simp [hset, Nat.card_Icc]
    · rw [ih n hps htail, ih (n / q) hps htail, ← card_multiples n q qs hq hps hhead]
      have hset : survivors n (q :: qs) = (survivors n qs).filter (¬ q ∣ ·) := by
        ext a
        simp only [mem_survivors, mem_filter, List.forall_mem_cons]
        tauto
      rw [hset]
      have hcard := card_filter_add_card_filter_not (s := survivors n qs) (p := (q ∣ ·))
      omega

private def smallPrimes (n : ℕ) : List ℕ :=
  (List.range (n.sqrt + 1)).filter (fun q ↦ decide q.Prime)

private lemma mem_smallPrimes {n q : ℕ} :
    q ∈ smallPrimes n ↔ q ≤ n.sqrt ∧ q.Prime := by
  simp [smallPrimes]

private lemma count_primes_via_sift {n : ℕ} (hn : 1 ≤ n) :
    Nat.count Nat.Prime (n + 1) =
      sift n (smallPrimes n) + (smallPrimes n).length - 1 := by
  classical
  let big := (Icc (n.sqrt + 1) n).filter Nat.Prime
  have hs : survivors n (smallPrimes n) = insert 1 big := by
    ext a
    simp only [mem_survivors, mem_insert, big, mem_filter, mem_Icc]
    constructor
    · rintro ⟨ha1, han, h⟩
      by_cases ha : a = 1
      · exact Or.inl ha
      have hp : a.Prime := by
        by_contra hnp
        have hmin := Nat.minFac_prime ha
        have hsmall : a.minFac ≤ n.sqrt :=
          Nat.le_sqrt'.2 ((Nat.minFac_sq_le_self ha1 hnp).trans han)
        exact h a.minFac (mem_smallPrimes.2 ⟨hsmall, hmin⟩) (Nat.minFac_dvd a)
      have hlarge : n.sqrt < a := by
        by_contra! hl
        exact h a (mem_smallPrimes.2 ⟨hl, hp⟩) (dvd_refl a)
      exact Or.inr ⟨⟨hlarge, han⟩, hp⟩
    · rintro (rfl | ⟨⟨hl, ha⟩, hp⟩)
      · refine ⟨le_rfl, hn, ?_⟩
        intro q hq hd
        have hqp := (mem_smallPrimes.1 hq).2.two_le
        have := Nat.le_of_dvd (by decide : 0 < 1) hd
        omega
      · refine ⟨by omega, ha, ?_⟩
        intro q hq hd
        obtain ⟨hq', hqp⟩ := mem_smallPrimes.1 hq
        rcases (Nat.dvd_prime hp).1 hd with h | h
        · exact hqp.ne_one h
        · omega
  have horden : (smallPrimes n).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hsift := sift_eq_card n (smallPrimes n) (fun q hq ↦ (mem_smallPrimes.1 hq).2) horden
  have h1 : 1 ∉ big := fun h ↦ Nat.not_prime_one (mem_filter.1 h).2
  rw [hs, card_insert_of_notMem h1] at hsift
  let small := (range (n.sqrt + 1)).filter Nat.Prime
  have hsmall (q : ℕ) : q ∈ small ↔ q ≤ n.sqrt ∧ q.Prime := by
    simp [small]
  have hsml : small = (smallPrimes n).toFinset := by
    ext q
    rw [hsmall, List.mem_toFinset, mem_smallPrimes]
  have hcard : small.card = (smallPrimes n).length := by
    rw [hsml, List.toFinset_card_of_nodup (horden.imp Nat.ne_of_lt)]
  have hunion : ((range (n + 1)).filter Nat.Prime) = small ∪ big := by
    ext q
    rw [mem_union, hsmall]
    simp only [mem_filter, mem_range, big, mem_Icc]
    have hn' := Nat.sqrt_le_self n
    constructor
    · rintro ⟨hq, hp⟩
      by_cases h : q ≤ n.sqrt
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨hq, hp⟩ | ⟨⟨_, hq⟩, hp⟩) <;> exact ⟨by omega, hp⟩
  have hd : Disjoint small big := by
    refine disjoint_left.2 ?_
    intro q hq hqb
    have hq' := (hsmall q).1 hq
    have hb := mem_Icc.1 (mem_filter.1 hqb).1
    omega
  rw [Nat.count_eq_card_filter_range, hunion, card_union_of_disjoint hd, hcard, hsift]
  omega


private def primes110 : List ℕ := []
private def primes109 : List ℕ := 601 :: primes110
private def primes108 : List ℕ := 599 :: primes109
private def primes107 : List ℕ := 593 :: primes108
private def primes106 : List ℕ := 587 :: primes107
private def primes105 : List ℕ := 577 :: primes106
private def primes104 : List ℕ := 571 :: primes105
private def primes103 : List ℕ := 569 :: primes104
private def primes102 : List ℕ := 563 :: primes103
private def primes101 : List ℕ := 557 :: primes102
private def primes100 : List ℕ := 547 :: primes101
private def primes99 : List ℕ := 541 :: primes100
private def primes98 : List ℕ := 523 :: primes99
private def primes97 : List ℕ := 521 :: primes98
private def primes96 : List ℕ := 509 :: primes97
private def primes95 : List ℕ := 503 :: primes96
private def primes94 : List ℕ := 499 :: primes95
private def primes93 : List ℕ := 491 :: primes94
private def primes92 : List ℕ := 487 :: primes93
private def primes91 : List ℕ := 479 :: primes92
private def primes90 : List ℕ := 467 :: primes91
private def primes89 : List ℕ := 463 :: primes90
private def primes88 : List ℕ := 461 :: primes89
private def primes87 : List ℕ := 457 :: primes88
private def primes86 : List ℕ := 449 :: primes87
private def primes85 : List ℕ := 443 :: primes86
private def primes84 : List ℕ := 439 :: primes85
private def primes83 : List ℕ := 433 :: primes84
private def primes82 : List ℕ := 431 :: primes83
private def primes81 : List ℕ := 421 :: primes82
private def primes80 : List ℕ := 419 :: primes81
private def primes79 : List ℕ := 409 :: primes80
private def primes78 : List ℕ := 401 :: primes79
private def primes77 : List ℕ := 397 :: primes78
private def primes76 : List ℕ := 389 :: primes77
private def primes75 : List ℕ := 383 :: primes76
private def primes74 : List ℕ := 379 :: primes75
private def primes73 : List ℕ := 373 :: primes74
private def primes72 : List ℕ := 367 :: primes73
private def primes71 : List ℕ := 359 :: primes72
private def primes70 : List ℕ := 353 :: primes71
private def primes69 : List ℕ := 349 :: primes70
private def primes68 : List ℕ := 347 :: primes69
private def primes67 : List ℕ := 337 :: primes68
private def primes66 : List ℕ := 331 :: primes67
private def primes65 : List ℕ := 317 :: primes66
private def primes64 : List ℕ := 313 :: primes65
private def primes63 : List ℕ := 311 :: primes64
private def primes62 : List ℕ := 307 :: primes63
private def primes61 : List ℕ := 293 :: primes62
private def primes60 : List ℕ := 283 :: primes61
private def primes59 : List ℕ := 281 :: primes60
private def primes58 : List ℕ := 277 :: primes59
private def primes57 : List ℕ := 271 :: primes58
private def primes56 : List ℕ := 269 :: primes57
private def primes55 : List ℕ := 263 :: primes56
private def primes54 : List ℕ := 257 :: primes55
private def primes53 : List ℕ := 251 :: primes54
private def primes52 : List ℕ := 241 :: primes53
private def primes51 : List ℕ := 239 :: primes52
private def primes50 : List ℕ := 233 :: primes51
private def primes49 : List ℕ := 229 :: primes50
private def primes48 : List ℕ := 227 :: primes49
private def primes47 : List ℕ := 223 :: primes48
private def primes46 : List ℕ := 211 :: primes47
private def primes45 : List ℕ := 199 :: primes46
private def primes44 : List ℕ := 197 :: primes45
private def primes43 : List ℕ := 193 :: primes44
private def primes42 : List ℕ := 191 :: primes43
private def primes41 : List ℕ := 181 :: primes42
private def primes40 : List ℕ := 179 :: primes41
private def primes39 : List ℕ := 173 :: primes40
private def primes38 : List ℕ := 167 :: primes39
private def primes37 : List ℕ := 163 :: primes38
private def primes36 : List ℕ := 157 :: primes37
private def primes35 : List ℕ := 151 :: primes36
private def primes34 : List ℕ := 149 :: primes35
private def primes33 : List ℕ := 139 :: primes34
private def primes32 : List ℕ := 137 :: primes33
private def primes31 : List ℕ := 131 :: primes32
private def primes30 : List ℕ := 127 :: primes31
private def primes29 : List ℕ := 113 :: primes30
private def primes28 : List ℕ := 109 :: primes29
private def primes27 : List ℕ := 107 :: primes28
private def primes26 : List ℕ := 103 :: primes27
private def primes25 : List ℕ := 101 :: primes26
private def primes24 : List ℕ := 97 :: primes25
private def primes23 : List ℕ := 89 :: primes24
private def primes22 : List ℕ := 83 :: primes23
private def primes21 : List ℕ := 79 :: primes22
private def primes20 : List ℕ := 73 :: primes21
private def primes19 : List ℕ := 71 :: primes20
private def primes18 : List ℕ := 67 :: primes19
private def primes17 : List ℕ := 61 :: primes18
private def primes16 : List ℕ := 59 :: primes17
private def primes15 : List ℕ := 53 :: primes16
private def primes14 : List ℕ := 47 :: primes15
private def primes13 : List ℕ := 43 :: primes14
private def primes12 : List ℕ := 41 :: primes13
private def primes11 : List ℕ := 37 :: primes12
private def primes10 : List ℕ := 31 :: primes11
private def primes9 : List ℕ := 29 :: primes10
private def primes8 : List ℕ := 23 :: primes9
private def primes7 : List ℕ := 19 :: primes8
private def primes6 : List ℕ := 17 :: primes7
private def primes5 : List ℕ := 13 :: primes6
private def primes4 : List ℕ := 11 :: primes5
private def primes3 : List ℕ := 7 :: primes4
private def primes2 : List ℕ := 5 :: primes3
private def primes1 : List ℕ := 3 :: primes2
private def primes0 : List ℕ := 2 :: primes1

private lemma sift_join {n q a b : ℕ} {qs : List ℕ}
    (h : ¬ n < q) (ha : sift n qs = a) (hb : sift (n / q) qs = b) :
    sift n (q :: qs) = a - b := by rw [sift, if_neg h, ha, hb]

private lemma sift_367596_85 : sift 367596 primes85 = 350147 := by decide +kernel
private lemma sift_837_85 : sift 837 primes85 = 812 := by decide +kernel
private lemma sift_367596_84 : sift 367596 primes84 = 349335 :=
  sift_join (q := 439) (by decide) sift_367596_85 sift_837_85
private lemma sift_848_84 : sift 848 primes84 = 822 := by decide +kernel
private lemma sift_367596_83 : sift 367596 primes83 = 348513 :=
  sift_join (q := 433) (by decide) sift_367596_84 sift_848_84
private lemma sift_852_83 : sift 852 primes83 = 825 := by decide +kernel
private lemma sift_367596_82 : sift 367596 primes82 = 347688 :=
  sift_join (q := 431) (by decide) sift_367596_83 sift_852_83
private lemma sift_873_82 : sift 873 primes82 = 843 := by decide +kernel
private lemma sift_367596_81 : sift 367596 primes81 = 346845 :=
  sift_join (q := 421) (by decide) sift_367596_82 sift_873_82
private lemma sift_877_81 : sift 877 primes81 = 845 := by decide +kernel
private lemma sift_367596_80 : sift 367596 primes80 = 346000 :=
  sift_join (q := 419) (by decide) sift_367596_81 sift_877_81
private lemma sift_898_80 : sift 898 primes80 = 861 := by decide +kernel
private lemma sift_367596_79 : sift 367596 primes79 = 345139 :=
  sift_join (q := 409) (by decide) sift_367596_80 sift_898_80
private lemma sift_916_79 : sift 916 primes79 = 876 := by decide +kernel
private lemma sift_367596_78 : sift 367596 primes78 = 344263 :=
  sift_join (q := 401) (by decide) sift_367596_79 sift_916_79
private lemma sift_925_78 : sift 925 primes78 = 882 := by decide +kernel
private lemma sift_367596_77 : sift 367596 primes77 = 343381 :=
  sift_join (q := 397) (by decide) sift_367596_78 sift_925_78
private lemma sift_944_77 : sift 944 primes77 = 897 := by decide +kernel
private lemma sift_367596_76 : sift 367596 primes76 = 342484 :=
  sift_join (q := 389) (by decide) sift_367596_77 sift_944_77
private lemma sift_959_76 : sift 959 primes76 = 909 := by decide +kernel
private lemma sift_367596_75 : sift 367596 primes75 = 341575 :=
  sift_join (q := 383) (by decide) sift_367596_76 sift_959_76
private lemma sift_969_75 : sift 969 primes75 = 917 := by decide +kernel
private lemma sift_367596_74 : sift 367596 primes74 = 340658 :=
  sift_join (q := 379) (by decide) sift_367596_75 sift_969_75
private lemma sift_985_74 : sift 985 primes74 = 929 := by decide +kernel
private lemma sift_367596_73 : sift 367596 primes73 = 339729 :=
  sift_join (q := 373) (by decide) sift_367596_74 sift_985_74
private lemma sift_1001_73 : sift 1001 primes73 = 942 := by decide +kernel
private lemma sift_367596_72 : sift 367596 primes72 = 338787 :=
  sift_join (q := 367) (by decide) sift_367596_73 sift_1001_73
private lemma sift_1023_72 : sift 1023 primes72 = 960 := by decide +kernel
private lemma sift_367596_71 : sift 367596 primes71 = 337827 :=
  sift_join (q := 359) (by decide) sift_367596_72 sift_1023_72
private lemma sift_1041_71 : sift 1041 primes71 = 976 := by decide +kernel
private lemma sift_367596_70 : sift 367596 primes70 = 336851 :=
  sift_join (q := 353) (by decide) sift_367596_71 sift_1041_71
private lemma sift_1053_70 : sift 1053 primes70 = 984 := by decide +kernel
private lemma sift_367596_69 : sift 367596 primes69 = 335867 :=
  sift_join (q := 349) (by decide) sift_367596_70 sift_1053_70
private lemma sift_1059_69 : sift 1059 primes69 = 986 := by decide +kernel
private lemma sift_367596_68 : sift 367596 primes68 = 334881 :=
  sift_join (q := 347) (by decide) sift_367596_69 sift_1059_69
private lemma sift_1090_68 : sift 1090 primes68 = 1012 := by decide +kernel
private lemma sift_367596_67 : sift 367596 primes67 = 333869 :=
  sift_join (q := 337) (by decide) sift_367596_68 sift_1090_68
private lemma sift_1110_67 : sift 1110 primes67 = 1027 := by decide +kernel
private lemma sift_367596_66 : sift 367596 primes66 = 332842 :=
  sift_join (q := 331) (by decide) sift_367596_67 sift_1110_67
private lemma sift_1159_66 : sift 1159 primes66 = 1065 := by decide +kernel
private lemma sift_367596_65 : sift 367596 primes65 = 331777 :=
  sift_join (q := 317) (by decide) sift_367596_66 sift_1159_66
private lemma sift_1174_65 : sift 1174 primes65 = 1075 := by decide +kernel
private lemma sift_367596_64 : sift 367596 primes64 = 330702 :=
  sift_join (q := 313) (by decide) sift_367596_65 sift_1174_65
private lemma sift_1181_64 : sift 1181 primes64 = 1079 := by decide +kernel
private lemma sift_367596_63 : sift 367596 primes63 = 329623 :=
  sift_join (q := 311) (by decide) sift_367596_64 sift_1181_64
private lemma sift_1197_63 : sift 1197 primes63 = 1090 := by decide +kernel
private lemma sift_367596_62 : sift 367596 primes62 = 328533 :=
  sift_join (q := 307) (by decide) sift_367596_63 sift_1197_63
private lemma sift_1254_62 : sift 1254 primes62 = 1137 := by decide +kernel
private lemma sift_367596_61 : sift 367596 primes61 = 327396 :=
  sift_join (q := 293) (by decide) sift_367596_62 sift_1254_62
private lemma sift_1298_61 : sift 1298 primes61 = 1173 := by decide +kernel
private lemma sift_367596_60 : sift 367596 primes60 = 326223 :=
  sift_join (q := 283) (by decide) sift_367596_61 sift_1298_61
private lemma sift_1308_60 : sift 1308 primes60 = 1178 := by decide +kernel
private lemma sift_367596_59 : sift 367596 primes59 = 325045 :=
  sift_join (q := 281) (by decide) sift_367596_60 sift_1308_60
private lemma sift_1327_59 : sift 1327 primes59 = 1191 := by decide +kernel
private lemma sift_367596_58 : sift 367596 primes58 = 323854 :=
  sift_join (q := 277) (by decide) sift_367596_59 sift_1327_59
private lemma sift_1356_58 : sift 1356 primes58 = 1213 := by decide +kernel
private lemma sift_367596_57 : sift 367596 primes57 = 322641 :=
  sift_join (q := 271) (by decide) sift_367596_58 sift_1356_58
private lemma sift_1366_57 : sift 1366 primes57 = 1218 := by decide +kernel
private lemma sift_367596_56 : sift 367596 primes56 = 321423 :=
  sift_join (q := 269) (by decide) sift_367596_57 sift_1366_57
private lemma sift_1397_56 : sift 1397 primes56 = 1238 := by decide +kernel
private lemma sift_367596_55 : sift 367596 primes55 = 320185 :=
  sift_join (q := 263) (by decide) sift_367596_56 sift_1397_56
private lemma sift_1430_55 : sift 1430 primes55 = 1262 := by decide +kernel
private lemma sift_367596_54 : sift 367596 primes54 = 318923 :=
  sift_join (q := 257) (by decide) sift_367596_55 sift_1430_55
private lemma sift_1464_54 : sift 1464 primes54 = 1288 := by decide +kernel
private lemma sift_367596_53 : sift 367596 primes53 = 317635 :=
  sift_join (q := 251) (by decide) sift_367596_54 sift_1464_54
private lemma sift_1525_53 : sift 1525 primes53 = 1336 := by decide +kernel
private lemma sift_367596_52 : sift 367596 primes52 = 316299 :=
  sift_join (q := 241) (by decide) sift_367596_53 sift_1525_53
private lemma sift_1538_52 : sift 1538 primes52 = 1340 := by decide +kernel
private lemma sift_367596_51 : sift 367596 primes51 = 314959 :=
  sift_join (q := 239) (by decide) sift_367596_52 sift_1538_52
private lemma sift_1577_51 : sift 1577 primes51 = 1367 := by decide +kernel
private lemma sift_367596_50 : sift 367596 primes50 = 313592 :=
  sift_join (q := 233) (by decide) sift_367596_51 sift_1577_51
private lemma sift_1605_50 : sift 1605 primes50 = 1385 := by decide +kernel
private lemma sift_367596_49 : sift 367596 primes49 = 312207 :=
  sift_join (q := 229) (by decide) sift_367596_50 sift_1605_50
private lemma sift_1619_49 : sift 1619 primes49 = 1391 := by decide +kernel
private lemma sift_367596_48 : sift 367596 primes48 = 310816 :=
  sift_join (q := 227) (by decide) sift_367596_49 sift_1619_49
private lemma sift_1648_48 : sift 1648 primes48 = 1408 := by decide +kernel
private lemma sift_367596_47 : sift 367596 primes47 = 309408 :=
  sift_join (q := 223) (by decide) sift_367596_48 sift_1648_48
private lemma sift_1742_47 : sift 1742 primes47 = 1478 := by decide +kernel
private lemma sift_367596_46 : sift 367596 primes46 = 307930 :=
  sift_join (q := 211) (by decide) sift_367596_47 sift_1742_47
private lemma sift_1847_46 : sift 1847 primes46 = 1554 := by decide +kernel
private lemma sift_367596_45 : sift 367596 primes45 = 306376 :=
  sift_join (q := 199) (by decide) sift_367596_46 sift_1847_46
private lemma sift_1865_45 : sift 1865 primes45 = 1560 := by decide +kernel
private lemma sift_367596_44 : sift 367596 primes44 = 304816 :=
  sift_join (q := 197) (by decide) sift_367596_45 sift_1865_45
private lemma sift_1904_44 : sift 1904 primes44 = 1582 := by decide +kernel
private lemma sift_367596_43 : sift 367596 primes43 = 303234 :=
  sift_join (q := 193) (by decide) sift_367596_44 sift_1904_44
private lemma sift_1924_43 : sift 1924 primes43 = 1590 := by decide +kernel
private lemma sift_367596_42 : sift 367596 primes42 = 301644 :=
  sift_join (q := 191) (by decide) sift_367596_43 sift_1924_43
private lemma sift_2030_42 : sift 2030 primes42 = 1668 := by decide +kernel
private lemma sift_367596_41 : sift 367596 primes41 = 299976 :=
  sift_join (q := 181) (by decide) sift_367596_42 sift_2030_42
private lemma sift_2053_41 : sift 2053 primes41 = 1676 := by decide +kernel
private lemma sift_367596_40 : sift 367596 primes40 = 298300 :=
  sift_join (q := 179) (by decide) sift_367596_41 sift_2053_41
private lemma sift_2124_40 : sift 2124 primes40 = 1722 := by decide +kernel
private lemma sift_367596_39 : sift 367596 primes39 = 296578 :=
  sift_join (q := 173) (by decide) sift_367596_40 sift_2124_40
private lemma sift_2201_39 : sift 2201 primes39 = 1770 := by decide +kernel
private lemma sift_367596_38 : sift 367596 primes38 = 294808 :=
  sift_join (q := 167) (by decide) sift_367596_39 sift_2201_39
private lemma sift_2255_38 : sift 2255 primes38 = 1800 := by decide +kernel
private lemma sift_367596_37 : sift 367596 primes37 = 293008 :=
  sift_join (q := 163) (by decide) sift_367596_38 sift_2255_38
private lemma sift_2341_37 : sift 2341 primes37 = 1850 := by decide +kernel
private lemma sift_367596_36 : sift 367596 primes36 = 291158 :=
  sift_join (q := 157) (by decide) sift_367596_37 sift_2341_37
private lemma sift_2434_36 : sift 2434 primes36 = 1910 := by decide +kernel
private lemma sift_367596_35 : sift 367596 primes35 = 289248 :=
  sift_join (q := 151) (by decide) sift_367596_36 sift_2434_36
private lemma sift_2467_35 : sift 2467 primes35 = 1919 := by decide +kernel
private lemma sift_367596_34 : sift 367596 primes34 = 287329 :=
  sift_join (q := 149) (by decide) sift_367596_35 sift_2467_35
private lemma sift_2644_34 : sift 2644 primes34 = 2039 := by decide +kernel
private lemma sift_367596_33 : sift 367596 primes33 = 285290 :=
  sift_join (q := 139) (by decide) sift_367596_34 sift_2644_34
private lemma sift_2683_33 : sift 2683 primes33 = 2049 := by decide +kernel
private lemma sift_367596_32 : sift 367596 primes32 = 283241 :=
  sift_join (q := 137) (by decide) sift_367596_33 sift_2683_33
private lemma sift_2806_32 : sift 2806 primes32 = 2120 := by decide +kernel
private lemma sift_367596_31 : sift 367596 primes31 = 281121 :=
  sift_join (q := 131) (by decide) sift_367596_32 sift_2806_32
private lemma sift_2894_31 : sift 2894 primes31 = 2162 := by decide +kernel
private lemma sift_367596_30 : sift 367596 primes30 = 278959 :=
  sift_join (q := 127) (by decide) sift_367596_31 sift_2894_31
private lemma sift_3253_30 : sift 3253 primes30 = 2403 := by decide +kernel
private lemma sift_367596_29 : sift 367596 primes29 = 276556 :=
  sift_join (q := 113) (by decide) sift_367596_30 sift_3253_30
private lemma sift_3372_29 : sift 3372 primes29 = 2462 := by decide +kernel
private lemma sift_367596_28 : sift 367596 primes28 = 274094 :=
  sift_join (q := 109) (by decide) sift_367596_29 sift_3372_29
private lemma sift_3435_28 : sift 3435 primes28 = 2473 := by decide +kernel
private lemma sift_367596_27 : sift 367596 primes27 = 271621 :=
  sift_join (q := 107) (by decide) sift_367596_28 sift_3435_28
private lemma sift_3568_27 : sift 3568 primes27 = 2535 := by decide +kernel
private lemma sift_367596_26 : sift 367596 primes26 = 269086 :=
  sift_join (q := 103) (by decide) sift_367596_27 sift_3568_27
private lemma sift_3639_26 : sift 3639 primes26 = 2546 := by decide +kernel
private lemma sift_367596_25 : sift 367596 primes25 = 266540 :=
  sift_join (q := 101) (by decide) sift_367596_26 sift_3639_26
private lemma sift_3789_25 : sift 3789 primes25 = 2618 := by decide +kernel
private lemma sift_367596_24 : sift 367596 primes24 = 263922 :=
  sift_join (q := 97) (by decide) sift_367596_25 sift_3789_25
private lemma sift_4130_24 : sift 4130 primes24 = 2805 := by decide +kernel
private lemma sift_367596_23 : sift 367596 primes23 = 261117 :=
  sift_join (q := 89) (by decide) sift_367596_24 sift_4130_24
private lemma sift_4428_23 : sift 4428 primes23 = 2957 := by decide +kernel
private lemma sift_367596_22 : sift 367596 primes22 = 258160 :=
  sift_join (q := 83) (by decide) sift_367596_23 sift_4428_23
private lemma sift_4653_22 : sift 4653 primes22 = 3048 := by decide +kernel
private lemma sift_367596_21 : sift 367596 primes21 = 255112 :=
  sift_join (q := 79) (by decide) sift_367596_22 sift_4653_22
private lemma sift_5035_21 : sift 5035 primes21 = 3230 := by decide +kernel
private lemma sift_367596_20 : sift 367596 primes20 = 251882 :=
  sift_join (q := 73) (by decide) sift_367596_21 sift_5035_21
private lemma sift_5177_20 : sift 5177 primes20 = 3251 := by decide +kernel
private lemma sift_367596_19 : sift 367596 primes19 = 248631 :=
  sift_join (q := 71) (by decide) sift_367596_20 sift_5177_20
private lemma sift_5486_19 : sift 5486 primes19 = 3367 := by decide +kernel
private lemma sift_367596_18 : sift 367596 primes18 = 245264 :=
  sift_join (q := 67) (by decide) sift_367596_19 sift_5486_19
private lemma sift_6026_18 : sift 6026 primes18 = 3607 := by decide +kernel
private lemma sift_367596_17 : sift 367596 primes17 = 241657 :=
  sift_join (q := 61) (by decide) sift_367596_18 sift_6026_18
private lemma sift_6230_17 : sift 6230 primes17 = 3638 := by decide +kernel
private lemma sift_367596_16 : sift 367596 primes16 = 238019 :=
  sift_join (q := 59) (by decide) sift_367596_17 sift_6230_17
private lemma sift_6935_16 : sift 6935 primes16 = 3954 := by decide +kernel
private lemma sift_367596_15 : sift 367596 primes15 = 234065 :=
  sift_join (q := 53) (by decide) sift_367596_16 sift_6935_16
private lemma sift_7821_15 : sift 7821 primes15 = 4336 := by decide +kernel
private lemma sift_367596_14 : sift 367596 primes14 = 229729 :=
  sift_join (q := 47) (by decide) sift_367596_15 sift_7821_15
private lemma sift_8548_14 : sift 8548 primes14 = 4607 := by decide +kernel
private lemma sift_367596_13 : sift 367596 primes13 = 225122 :=
  sift_join (q := 43) (by decide) sift_367596_14 sift_8548_14
private lemma sift_8965_13 : sift 8965 primes13 = 4679 := by decide +kernel
private lemma sift_367596_12 : sift 367596 primes12 = 220443 :=
  sift_join (q := 41) (by decide) sift_367596_13 sift_8965_13
private lemma sift_9935_12 : sift 9935 primes12 = 5042 := by decide +kernel
private lemma sift_367596_11 : sift 367596 primes11 = 215401 :=
  sift_join (q := 37) (by decide) sift_367596_12 sift_9935_12
private lemma sift_11857_14 : sift 11857 primes14 = 6469 := by decide +kernel
private lemma sift_275_14 : sift 275 primes14 = 195 := by decide +kernel
private lemma sift_11857_13 : sift 11857 primes13 = 6274 :=
  sift_join (q := 43) (by decide) sift_11857_14 sift_275_14
private lemma sift_289_13 : sift 289 primes13 = 197 := by decide +kernel
private lemma sift_11857_12 : sift 11857 primes12 = 6077 :=
  sift_join (q := 41) (by decide) sift_11857_13 sift_289_13
private lemma sift_320_12 : sift 320 primes12 = 204 := by decide +kernel
private lemma sift_11857_11 : sift 11857 primes11 = 5873 :=
  sift_join (q := 37) (by decide) sift_11857_12 sift_320_12
private lemma sift_367596_10 : sift 367596 primes10 = 209528 :=
  sift_join (q := 31) (by decide) sift_367596_11 sift_11857_11
private lemma sift_12675_14 : sift 12675 primes14 = 6934 := by decide +kernel
private lemma sift_294_14 : sift 294 primes14 = 205 := by decide +kernel
private lemma sift_12675_13 : sift 12675 primes13 = 6729 :=
  sift_join (q := 43) (by decide) sift_12675_14 sift_294_14
private lemma sift_309_13 : sift 309 primes13 = 206 := by decide +kernel
private lemma sift_12675_12 : sift 12675 primes12 = 6523 :=
  sift_join (q := 41) (by decide) sift_12675_13 sift_309_13
private lemma sift_342_12 : sift 342 primes12 = 215 := by decide +kernel
private lemma sift_12675_11 : sift 12675 primes11 = 6308 :=
  sift_join (q := 37) (by decide) sift_12675_12 sift_342_12
private lemma sift_408_11 : sift 408 primes11 = 236 := by decide +kernel
private lemma sift_12675_10 : sift 12675 primes10 = 6072 :=
  sift_join (q := 31) (by decide) sift_12675_11 sift_408_11
private lemma sift_367596_9 : sift 367596 primes9 = 203456 :=
  sift_join (q := 29) (by decide) sift_367596_10 sift_12675_10
private lemma sift_15982_17 : sift 15982 primes17 = 9505 := by decide +kernel
private lemma sift_270_17 : sift 270 primes17 = 206 := by decide +kernel
private lemma sift_15982_16 : sift 15982 primes16 = 9299 :=
  sift_join (q := 59) (by decide) sift_15982_17 sift_270_17
private lemma sift_301_16 : sift 301 primes16 = 221 := by decide +kernel
private lemma sift_15982_15 : sift 15982 primes15 = 9078 :=
  sift_join (q := 53) (by decide) sift_15982_16 sift_301_16
private lemma sift_340_15 : sift 340 primes15 = 235 := by decide +kernel
private lemma sift_15982_14 : sift 15982 primes14 = 8843 :=
  sift_join (q := 47) (by decide) sift_15982_15 sift_340_15
private lemma sift_371_14 : sift 371 primes14 = 245 := by decide +kernel
private lemma sift_15982_13 : sift 15982 primes13 = 8598 :=
  sift_join (q := 43) (by decide) sift_15982_14 sift_371_14
private lemma sift_389_13 : sift 389 primes13 = 245 := by decide +kernel
private lemma sift_15982_12 : sift 15982 primes12 = 8353 :=
  sift_join (q := 41) (by decide) sift_15982_13 sift_389_13
private lemma sift_431_12 : sift 431 primes12 = 253 := by decide +kernel
private lemma sift_15982_11 : sift 15982 primes11 = 8100 :=
  sift_join (q := 37) (by decide) sift_15982_12 sift_431_12
private lemma sift_515_11 : sift 515 primes11 = 277 := by decide +kernel
private lemma sift_15982_10 : sift 15982 primes10 = 7823 :=
  sift_join (q := 31) (by decide) sift_15982_11 sift_515_11
private lemma sift_551_10 : sift 551 primes10 = 273 := by decide +kernel
private lemma sift_15982_9 : sift 15982 primes9 = 7550 :=
  sift_join (q := 29) (by decide) sift_15982_10 sift_551_10
private lemma sift_367596_8 : sift 367596 primes8 = 195906 :=
  sift_join (q := 23) (by decide) sift_367596_9 sift_15982_9
private lemma sift_19347_19 : sift 19347 primes19 = 12048 := by decide +kernel
private lemma sift_288_19 : sift 288 primes19 = 225 := by decide +kernel
private lemma sift_19347_18 : sift 19347 primes18 = 11823 :=
  sift_join (q := 67) (by decide) sift_19347_19 sift_288_19
private lemma sift_317_18 : sift 317 primes18 = 237 := by decide +kernel
private lemma sift_19347_17 : sift 19347 primes17 = 11586 :=
  sift_join (q := 61) (by decide) sift_19347_18 sift_317_18
private lemma sift_327_17 : sift 327 primes17 = 239 := by decide +kernel
private lemma sift_19347_16 : sift 19347 primes16 = 11347 :=
  sift_join (q := 59) (by decide) sift_19347_17 sift_327_17
private lemma sift_365_16 : sift 365 primes16 = 255 := by decide +kernel
private lemma sift_19347_15 : sift 19347 primes15 = 11092 :=
  sift_join (q := 53) (by decide) sift_19347_16 sift_365_16
private lemma sift_411_15 : sift 411 primes15 = 274 := by decide +kernel
private lemma sift_19347_14 : sift 19347 primes14 = 10818 :=
  sift_join (q := 47) (by decide) sift_19347_15 sift_411_15
private lemma sift_449_14 : sift 449 primes14 = 282 := by decide +kernel
private lemma sift_19347_13 : sift 19347 primes13 = 10536 :=
  sift_join (q := 43) (by decide) sift_19347_14 sift_449_14
private lemma sift_471_13 : sift 471 primes13 = 282 := by decide +kernel
private lemma sift_19347_12 : sift 19347 primes12 = 10254 :=
  sift_join (q := 41) (by decide) sift_19347_13 sift_471_13
private lemma sift_522_12 : sift 522 primes12 = 293 := by decide +kernel
private lemma sift_19347_11 : sift 19347 primes11 = 9961 :=
  sift_join (q := 37) (by decide) sift_19347_12 sift_522_12
private lemma sift_624_11 : sift 624 primes11 = 320 := by decide +kernel
private lemma sift_19347_10 : sift 19347 primes10 = 9641 :=
  sift_join (q := 31) (by decide) sift_19347_11 sift_624_11
private lemma sift_667_10 : sift 667 primes10 = 321 := by decide +kernel
private lemma sift_19347_9 : sift 19347 primes9 = 9320 :=
  sift_join (q := 29) (by decide) sift_19347_10 sift_667_10
private lemma sift_841_9 : sift 841 primes9 = 368 := by decide +kernel
private lemma sift_19347_8 : sift 19347 primes8 = 8952 :=
  sift_join (q := 23) (by decide) sift_19347_9 sift_841_9
private lemma sift_367596_7 : sift 367596 primes7 = 186954 :=
  sift_join (q := 19) (by decide) sift_367596_8 sift_19347_8
private lemma sift_21623_21 : sift 21623 primes21 = 13987 := by decide +kernel
private lemma sift_296_21 : sift 296 primes21 = 238 := by decide +kernel
private lemma sift_21623_20 : sift 21623 primes20 = 13749 :=
  sift_join (q := 73) (by decide) sift_21623_21 sift_296_21
private lemma sift_304_20 : sift 304 primes20 = 239 := by decide +kernel
private lemma sift_21623_19 : sift 21623 primes19 = 13510 :=
  sift_join (q := 71) (by decide) sift_21623_20 sift_304_20
private lemma sift_322_19 : sift 322 primes19 = 245 := by decide +kernel
private lemma sift_21623_18 : sift 21623 primes18 = 13265 :=
  sift_join (q := 67) (by decide) sift_21623_19 sift_322_19
private lemma sift_354_18 : sift 354 primes18 = 261 := by decide +kernel
private lemma sift_21623_17 : sift 21623 primes17 = 13004 :=
  sift_join (q := 61) (by decide) sift_21623_18 sift_354_18
private lemma sift_366_17 : sift 366 primes17 = 261 := by decide +kernel
private lemma sift_21623_16 : sift 21623 primes16 = 12743 :=
  sift_join (q := 59) (by decide) sift_21623_17 sift_366_17
private lemma sift_407_16 : sift 407 primes16 = 279 := by decide +kernel
private lemma sift_21623_15 : sift 21623 primes15 = 12464 :=
  sift_join (q := 53) (by decide) sift_21623_16 sift_407_16
private lemma sift_460_15 : sift 460 primes15 = 297 := by decide +kernel
private lemma sift_21623_14 : sift 21623 primes14 = 12167 :=
  sift_join (q := 47) (by decide) sift_21623_15 sift_460_15
private lemma sift_502_14 : sift 502 primes14 = 307 := by decide +kernel
private lemma sift_21623_13 : sift 21623 primes13 = 11860 :=
  sift_join (q := 43) (by decide) sift_21623_14 sift_502_14
private lemma sift_527_13 : sift 527 primes13 = 307 := by decide +kernel
private lemma sift_21623_12 : sift 21623 primes12 = 11553 :=
  sift_join (q := 41) (by decide) sift_21623_13 sift_527_13
private lemma sift_584_12 : sift 584 primes12 = 316 := by decide +kernel
private lemma sift_21623_11 : sift 21623 primes11 = 11237 :=
  sift_join (q := 37) (by decide) sift_21623_12 sift_584_12
private lemma sift_697_11 : sift 697 primes11 = 356 := by decide +kernel
private lemma sift_21623_10 : sift 21623 primes10 = 10881 :=
  sift_join (q := 31) (by decide) sift_21623_11 sift_697_11
private lemma sift_745_10 : sift 745 primes10 = 355 := by decide +kernel
private lemma sift_21623_9 : sift 21623 primes9 = 10526 :=
  sift_join (q := 29) (by decide) sift_21623_10 sift_745_10
private lemma sift_940_9 : sift 940 primes9 = 405 := by decide +kernel
private lemma sift_21623_8 : sift 21623 primes8 = 10121 :=
  sift_join (q := 23) (by decide) sift_21623_9 sift_940_9
private lemma sift_1138_8 : sift 1138 primes8 = 436 := by decide +kernel
private lemma sift_21623_7 : sift 21623 primes7 = 9685 :=
  sift_join (q := 19) (by decide) sift_21623_8 sift_1138_8
private lemma sift_367596_6 : sift 367596 primes6 = 177269 :=
  sift_join (q := 17) (by decide) sift_367596_7 sift_21623_7
private lemma sift_28276_24 : sift 28276 primes24 = 19229 := by decide +kernel
private lemma sift_317_24 : sift 317 primes24 = 259 := by decide +kernel
private lemma sift_28276_23 : sift 28276 primes23 = 18970 :=
  sift_join (q := 89) (by decide) sift_28276_24 sift_317_24
private lemma sift_340_23 : sift 340 primes23 = 272 := by decide +kernel
private lemma sift_28276_22 : sift 28276 primes22 = 18698 :=
  sift_join (q := 83) (by decide) sift_28276_23 sift_340_23
private lemma sift_357_22 : sift 357 primes22 = 280 := by decide +kernel
private lemma sift_28276_21 : sift 28276 primes21 = 18418 :=
  sift_join (q := 79) (by decide) sift_28276_22 sift_357_22
private lemma sift_387_21 : sift 387 primes21 = 296 := by decide +kernel
private lemma sift_28276_20 : sift 28276 primes20 = 18122 :=
  sift_join (q := 73) (by decide) sift_28276_21 sift_387_21
private lemma sift_398_20 : sift 398 primes20 = 295 := by decide +kernel
private lemma sift_28276_19 : sift 28276 primes19 = 17827 :=
  sift_join (q := 71) (by decide) sift_28276_20 sift_398_20
private lemma sift_422_19 : sift 422 primes19 = 304 := by decide +kernel
private lemma sift_28276_18 : sift 28276 primes18 = 17523 :=
  sift_join (q := 67) (by decide) sift_28276_19 sift_422_19
private lemma sift_463_18 : sift 463 primes18 = 320 := by decide +kernel
private lemma sift_28276_17 : sift 28276 primes17 = 17203 :=
  sift_join (q := 61) (by decide) sift_28276_18 sift_463_18
private lemma sift_479_17 : sift 479 primes17 = 322 := by decide +kernel
private lemma sift_28276_16 : sift 28276 primes16 = 16881 :=
  sift_join (q := 59) (by decide) sift_28276_17 sift_479_17
private lemma sift_533_16 : sift 533 primes16 = 344 := by decide +kernel
private lemma sift_28276_15 : sift 28276 primes15 = 16537 :=
  sift_join (q := 53) (by decide) sift_28276_16 sift_533_16
private lemma sift_601_15 : sift 601 primes15 = 363 := by decide +kernel
private lemma sift_28276_14 : sift 28276 primes14 = 16174 :=
  sift_join (q := 47) (by decide) sift_28276_15 sift_601_15
private lemma sift_657_14 : sift 657 primes14 = 384 := by decide +kernel
private lemma sift_28276_13 : sift 28276 primes13 = 15790 :=
  sift_join (q := 43) (by decide) sift_28276_14 sift_657_14
private lemma sift_689_13 : sift 689 primes13 = 386 := by decide +kernel
private lemma sift_28276_12 : sift 28276 primes12 = 15404 :=
  sift_join (q := 41) (by decide) sift_28276_13 sift_689_13
private lemma sift_764_12 : sift 764 primes12 = 408 := by decide +kernel
private lemma sift_28276_11 : sift 28276 primes11 = 14996 :=
  sift_join (q := 37) (by decide) sift_28276_12 sift_764_12
private lemma sift_912_11 : sift 912 primes11 = 455 := by decide +kernel
private lemma sift_28276_10 : sift 28276 primes10 = 14541 :=
  sift_join (q := 31) (by decide) sift_28276_11 sift_912_11
private lemma sift_975_10 : sift 975 primes10 = 451 := by decide +kernel
private lemma sift_28276_9 : sift 28276 primes9 = 14090 :=
  sift_join (q := 29) (by decide) sift_28276_10 sift_975_10
private lemma sift_1229_9 : sift 1229 primes9 = 513 := by decide +kernel
private lemma sift_28276_8 : sift 28276 primes8 = 13577 :=
  sift_join (q := 23) (by decide) sift_28276_9 sift_1229_9
private lemma sift_1488_8 : sift 1488 primes8 = 567 := by decide +kernel
private lemma sift_28276_7 : sift 28276 primes7 = 13010 :=
  sift_join (q := 19) (by decide) sift_28276_8 sift_1488_8
private lemma sift_1663_7 : sift 1663 primes7 = 565 := by decide +kernel
private lemma sift_28276_6 : sift 28276 primes6 = 12445 :=
  sift_join (q := 17) (by decide) sift_28276_7 sift_1663_7
private lemma sift_367596_5 : sift 367596 primes5 = 164824 :=
  sift_join (q := 13) (by decide) sift_367596_6 sift_28276_6
private lemma sift_33417_27 : sift 33417 primes27 = 23649 := by decide +kernel
private lemma sift_324_27 : sift 324 primes27 = 274 := by decide +kernel
private lemma sift_33417_26 : sift 33417 primes26 = 23375 :=
  sift_join (q := 103) (by decide) sift_33417_27 sift_324_27
private lemma sift_330_26 : sift 330 primes26 = 275 := by decide +kernel
private lemma sift_33417_25 : sift 33417 primes25 = 23100 :=
  sift_join (q := 101) (by decide) sift_33417_26 sift_330_26
private lemma sift_344_25 : sift 344 primes25 = 282 := by decide +kernel
private lemma sift_33417_24 : sift 33417 primes24 = 22818 :=
  sift_join (q := 97) (by decide) sift_33417_25 sift_344_25
private lemma sift_375_24 : sift 375 primes24 = 301 := by decide +kernel
private lemma sift_33417_23 : sift 33417 primes23 = 22517 :=
  sift_join (q := 89) (by decide) sift_33417_24 sift_375_24
private lemma sift_402_23 : sift 402 primes23 = 312 := by decide +kernel
private lemma sift_33417_22 : sift 33417 primes22 = 22205 :=
  sift_join (q := 83) (by decide) sift_33417_23 sift_402_23
private lemma sift_423_22 : sift 423 primes22 = 320 := by decide +kernel
private lemma sift_33417_21 : sift 33417 primes21 = 21885 :=
  sift_join (q := 79) (by decide) sift_33417_22 sift_423_22
private lemma sift_457_21 : sift 457 primes21 = 335 := by decide +kernel
private lemma sift_33417_20 : sift 33417 primes20 = 21550 :=
  sift_join (q := 73) (by decide) sift_33417_21 sift_457_21
private lemma sift_470_20 : sift 470 primes20 = 337 := by decide +kernel
private lemma sift_33417_19 : sift 33417 primes19 = 21213 :=
  sift_join (q := 71) (by decide) sift_33417_20 sift_470_20
private lemma sift_498_19 : sift 498 primes19 = 348 := by decide +kernel
private lemma sift_33417_18 : sift 33417 primes18 = 20865 :=
  sift_join (q := 67) (by decide) sift_33417_19 sift_498_19
private lemma sift_547_18 : sift 547 primes18 = 365 := by decide +kernel
private lemma sift_33417_17 : sift 33417 primes17 = 20500 :=
  sift_join (q := 61) (by decide) sift_33417_18 sift_547_18
private lemma sift_566_17 : sift 566 primes17 = 366 := by decide +kernel
private lemma sift_33417_16 : sift 33417 primes16 = 20134 :=
  sift_join (q := 59) (by decide) sift_33417_17 sift_566_17
private lemma sift_630_16 : sift 630 primes16 = 393 := by decide +kernel
private lemma sift_33417_15 : sift 33417 primes15 = 19741 :=
  sift_join (q := 53) (by decide) sift_33417_16 sift_630_16
private lemma sift_711_15 : sift 711 primes15 = 428 := by decide +kernel
private lemma sift_33417_14 : sift 33417 primes14 = 19313 :=
  sift_join (q := 47) (by decide) sift_33417_15 sift_711_15
private lemma sift_777_14 : sift 777 primes14 = 451 := by decide +kernel
private lemma sift_33417_13 : sift 33417 primes13 = 18862 :=
  sift_join (q := 43) (by decide) sift_33417_14 sift_777_14
private lemma sift_815_13 : sift 815 primes13 = 450 := by decide +kernel
private lemma sift_33417_12 : sift 33417 primes12 = 18412 :=
  sift_join (q := 41) (by decide) sift_33417_13 sift_815_13
private lemma sift_903_12 : sift 903 primes12 = 475 := by decide +kernel
private lemma sift_33417_11 : sift 33417 primes11 = 17937 :=
  sift_join (q := 37) (by decide) sift_33417_12 sift_903_12
private lemma sift_1077_11 : sift 1077 primes11 = 525 := by decide +kernel
private lemma sift_33417_10 : sift 33417 primes10 = 17412 :=
  sift_join (q := 31) (by decide) sift_33417_11 sift_1077_11
private lemma sift_1152_10 : sift 1152 primes10 = 521 := by decide +kernel
private lemma sift_33417_9 : sift 33417 primes9 = 16891 :=
  sift_join (q := 29) (by decide) sift_33417_10 sift_1152_10
private lemma sift_1452_9 : sift 1452 primes9 = 603 := by decide +kernel
private lemma sift_33417_8 : sift 33417 primes8 = 16288 :=
  sift_join (q := 23) (by decide) sift_33417_9 sift_1452_9
private lemma sift_1758_8 : sift 1758 primes8 = 664 := by decide +kernel
private lemma sift_33417_7 : sift 33417 primes7 = 15624 :=
  sift_join (q := 19) (by decide) sift_33417_8 sift_1758_8
private lemma sift_1965_7 : sift 1965 primes7 = 668 := by decide +kernel
private lemma sift_33417_6 : sift 33417 primes6 = 14956 :=
  sift_join (q := 17) (by decide) sift_33417_7 sift_1965_7
private lemma sift_2570_6 : sift 2570 primes6 = 798 := by decide +kernel
private lemma sift_33417_5 : sift 33417 primes5 = 14158 :=
  sift_join (q := 13) (by decide) sift_33417_6 sift_2570_6
private lemma sift_367596_4 : sift 367596 primes4 = 150666 :=
  sift_join (q := 11) (by decide) sift_367596_5 sift_33417_5
private lemma sift_52513_35 : sift 52513 primes35 = 40341 := by decide +kernel
private lemma sift_352_35 : sift 352 primes35 = 312 := by decide +kernel
private lemma sift_52513_34 : sift 52513 primes34 = 40029 :=
  sift_join (q := 149) (by decide) sift_52513_35 sift_352_35
private lemma sift_377_34 : sift 377 primes34 = 329 := by decide +kernel
private lemma sift_52513_33 : sift 52513 primes33 = 39700 :=
  sift_join (q := 139) (by decide) sift_52513_34 sift_377_34
private lemma sift_383_33 : sift 383 primes33 = 330 := by decide +kernel
private lemma sift_52513_32 : sift 52513 primes32 = 39370 :=
  sift_join (q := 137) (by decide) sift_52513_33 sift_383_33
private lemma sift_400_32 : sift 400 primes32 = 340 := by decide +kernel
private lemma sift_52513_31 : sift 52513 primes31 = 39030 :=
  sift_join (q := 131) (by decide) sift_52513_32 sift_400_32
private lemma sift_413_31 : sift 413 primes31 = 347 := by decide +kernel
private lemma sift_52513_30 : sift 52513 primes30 = 38683 :=
  sift_join (q := 127) (by decide) sift_52513_31 sift_413_31
private lemma sift_464_30 : sift 464 primes30 = 378 := by decide +kernel
private lemma sift_52513_29 : sift 52513 primes29 = 38305 :=
  sift_join (q := 113) (by decide) sift_52513_30 sift_464_30
private lemma sift_481_29 : sift 481 primes29 = 386 := by decide +kernel
private lemma sift_52513_28 : sift 52513 primes28 = 37919 :=
  sift_join (q := 109) (by decide) sift_52513_29 sift_481_29
private lemma sift_490_28 : sift 490 primes28 = 388 := by decide +kernel
private lemma sift_52513_27 : sift 52513 primes27 = 37531 :=
  sift_join (q := 107) (by decide) sift_52513_28 sift_490_28
private lemma sift_509_27 : sift 509 primes27 = 396 := by decide +kernel
private lemma sift_52513_26 : sift 52513 primes26 = 37135 :=
  sift_join (q := 103) (by decide) sift_52513_27 sift_509_27
private lemma sift_519_26 : sift 519 primes26 = 399 := by decide +kernel
private lemma sift_52513_25 : sift 52513 primes25 = 36736 :=
  sift_join (q := 101) (by decide) sift_52513_26 sift_519_26
private lemma sift_541_25 : sift 541 primes25 = 408 := by decide +kernel
private lemma sift_52513_24 : sift 52513 primes24 = 36328 :=
  sift_join (q := 97) (by decide) sift_52513_25 sift_541_25
private lemma sift_590_24 : sift 590 primes24 = 432 := by decide +kernel
private lemma sift_52513_23 : sift 52513 primes23 = 35896 :=
  sift_join (q := 89) (by decide) sift_52513_24 sift_590_24
private lemma sift_632_23 : sift 632 primes23 = 454 := by decide +kernel
private lemma sift_52513_22 : sift 52513 primes22 = 35442 :=
  sift_join (q := 83) (by decide) sift_52513_23 sift_632_23
private lemma sift_664_22 : sift 664 primes22 = 470 := by decide +kernel
private lemma sift_52513_21 : sift 52513 primes21 = 34972 :=
  sift_join (q := 79) (by decide) sift_52513_22 sift_664_22
private lemma sift_719_21 : sift 719 primes21 = 497 := by decide +kernel
private lemma sift_52513_20 : sift 52513 primes20 = 34475 :=
  sift_join (q := 73) (by decide) sift_52513_21 sift_719_21
private lemma sift_739_20 : sift 739 primes20 = 503 := by decide +kernel
private lemma sift_52513_19 : sift 52513 primes19 = 33972 :=
  sift_join (q := 71) (by decide) sift_52513_20 sift_739_20
private lemma sift_783_19 : sift 783 primes19 = 521 := by decide +kernel
private lemma sift_52513_18 : sift 52513 primes18 = 33451 :=
  sift_join (q := 67) (by decide) sift_52513_19 sift_783_19
private lemma sift_860_18 : sift 860 primes18 = 557 := by decide +kernel
private lemma sift_52513_17 : sift 52513 primes17 = 32894 :=
  sift_join (q := 61) (by decide) sift_52513_18 sift_860_18
private lemma sift_890_17 : sift 890 primes17 = 560 := by decide +kernel
private lemma sift_52513_16 : sift 52513 primes16 = 32334 :=
  sift_join (q := 59) (by decide) sift_52513_17 sift_890_17
private lemma sift_990_16 : sift 990 primes16 = 600 := by decide +kernel
private lemma sift_52513_15 : sift 52513 primes15 = 31734 :=
  sift_join (q := 53) (by decide) sift_52513_16 sift_990_16
private lemma sift_1117_15 : sift 1117 primes15 = 649 := by decide +kernel
private lemma sift_52513_14 : sift 52513 primes14 = 31085 :=
  sift_join (q := 47) (by decide) sift_52513_15 sift_1117_15
private lemma sift_1221_14 : sift 1221 primes14 = 675 := by decide +kernel
private lemma sift_52513_13 : sift 52513 primes13 = 30410 :=
  sift_join (q := 43) (by decide) sift_52513_14 sift_1221_14
private lemma sift_1280_13 : sift 1280 primes13 = 677 := by decide +kernel
private lemma sift_52513_12 : sift 52513 primes12 = 29733 :=
  sift_join (q := 41) (by decide) sift_52513_13 sift_1280_13
private lemma sift_1419_12 : sift 1419 primes12 = 710 := by decide +kernel
private lemma sift_52513_11 : sift 52513 primes11 = 29023 :=
  sift_join (q := 37) (by decide) sift_52513_12 sift_1419_12
private lemma sift_1693_11 : sift 1693 primes11 = 799 := by decide +kernel
private lemma sift_52513_10 : sift 52513 primes10 = 28224 :=
  sift_join (q := 31) (by decide) sift_52513_11 sift_1693_11
private lemma sift_1810_10 : sift 1810 primes10 = 797 := by decide +kernel
private lemma sift_52513_9 : sift 52513 primes9 = 27427 :=
  sift_join (q := 29) (by decide) sift_52513_10 sift_1810_10
private lemma sift_2283_9 : sift 2283 primes9 = 942 := by decide +kernel
private lemma sift_52513_8 : sift 52513 primes8 = 26485 :=
  sift_join (q := 23) (by decide) sift_52513_9 sift_2283_9
private lemma sift_2763_8 : sift 2763 primes8 = 1059 := by decide +kernel
private lemma sift_52513_7 : sift 52513 primes7 = 25426 :=
  sift_join (q := 19) (by decide) sift_52513_8 sift_2763_8
private lemma sift_3089_7 : sift 3089 primes7 = 1085 := by decide +kernel
private lemma sift_52513_6 : sift 52513 primes6 = 24341 :=
  sift_join (q := 17) (by decide) sift_52513_7 sift_3089_7
private lemma sift_4039_6 : sift 4039 primes6 = 1336 := by decide +kernel
private lemma sift_52513_5 : sift 52513 primes5 = 23005 :=
  sift_join (q := 13) (by decide) sift_52513_6 sift_4039_6
private lemma sift_4773_7 : sift 4773 primes7 = 1754 := by decide +kernel
private lemma sift_280_7 : sift 280 primes7 = 135 := by decide +kernel
private lemma sift_4773_6 : sift 4773 primes6 = 1619 :=
  sift_join (q := 17) (by decide) sift_4773_7 sift_280_7
private lemma sift_367_6 : sift 367 primes6 = 140 := by decide +kernel
private lemma sift_4773_5 : sift 4773 primes5 = 1479 :=
  sift_join (q := 13) (by decide) sift_4773_6 sift_367_6
private lemma sift_52513_4 : sift 52513 primes4 = 21526 :=
  sift_join (q := 11) (by decide) sift_52513_5 sift_4773_5
private lemma sift_367596_3 : sift 367596 primes3 = 129140 :=
  sift_join (q := 7) (by decide) sift_367596_4 sift_52513_4
private lemma sift_73519_42 : sift 73519 primes42 = 59451 := by decide +kernel
private lemma sift_406_42 : sift 406 primes42 = 365 := by decide +kernel
private lemma sift_73519_41 : sift 73519 primes41 = 59086 :=
  sift_join (q := 181) (by decide) sift_73519_42 sift_406_42
private lemma sift_410_41 : sift 410 primes41 = 366 := by decide +kernel
private lemma sift_73519_40 : sift 73519 primes40 = 58720 :=
  sift_join (q := 179) (by decide) sift_73519_41 sift_410_41
private lemma sift_424_40 : sift 424 primes40 = 375 := by decide +kernel
private lemma sift_73519_39 : sift 73519 primes39 = 58345 :=
  sift_join (q := 173) (by decide) sift_73519_40 sift_424_40
private lemma sift_440_39 : sift 440 primes39 = 386 := by decide +kernel
private lemma sift_73519_38 : sift 73519 primes38 = 57959 :=
  sift_join (q := 167) (by decide) sift_73519_39 sift_440_39
private lemma sift_451_38 : sift 451 primes38 = 392 := by decide +kernel
private lemma sift_73519_37 : sift 73519 primes37 = 57567 :=
  sift_join (q := 163) (by decide) sift_73519_38 sift_451_38
private lemma sift_468_37 : sift 468 primes37 = 400 := by decide +kernel
private lemma sift_73519_36 : sift 73519 primes36 = 57167 :=
  sift_join (q := 157) (by decide) sift_73519_37 sift_468_37
private lemma sift_486_36 : sift 486 primes36 = 412 := by decide +kernel
private lemma sift_73519_35 : sift 73519 primes35 = 56755 :=
  sift_join (q := 151) (by decide) sift_73519_36 sift_486_36
private lemma sift_493_35 : sift 493 primes35 = 413 := by decide +kernel
private lemma sift_73519_34 : sift 73519 primes34 = 56342 :=
  sift_join (q := 149) (by decide) sift_73519_35 sift_493_35
private lemma sift_528_34 : sift 528 primes34 = 435 := by decide +kernel
private lemma sift_73519_33 : sift 73519 primes33 = 55907 :=
  sift_join (q := 139) (by decide) sift_73519_34 sift_528_34
private lemma sift_536_33 : sift 536 primes33 = 440 := by decide +kernel
private lemma sift_73519_32 : sift 73519 primes32 = 55467 :=
  sift_join (q := 137) (by decide) sift_73519_33 sift_536_33
private lemma sift_561_32 : sift 561 primes32 = 452 := by decide +kernel
private lemma sift_73519_31 : sift 73519 primes31 = 55015 :=
  sift_join (q := 131) (by decide) sift_73519_32 sift_561_32
private lemma sift_578_31 : sift 578 primes31 = 458 := by decide +kernel
private lemma sift_73519_30 : sift 73519 primes30 = 54557 :=
  sift_join (q := 127) (by decide) sift_73519_31 sift_578_31
private lemma sift_650_30 : sift 650 primes30 = 509 := by decide +kernel
private lemma sift_73519_29 : sift 73519 primes29 = 54048 :=
  sift_join (q := 113) (by decide) sift_73519_30 sift_650_30
private lemma sift_674_29 : sift 674 primes29 = 522 := by decide +kernel
private lemma sift_73519_28 : sift 73519 primes28 = 53526 :=
  sift_join (q := 109) (by decide) sift_73519_29 sift_674_29
private lemma sift_687_28 : sift 687 primes28 = 525 := by decide +kernel
private lemma sift_73519_27 : sift 73519 primes27 = 53001 :=
  sift_join (q := 107) (by decide) sift_73519_28 sift_687_28
private lemma sift_713_27 : sift 713 primes27 = 539 := by decide +kernel
private lemma sift_73519_26 : sift 73519 primes26 = 52462 :=
  sift_join (q := 103) (by decide) sift_73519_27 sift_713_27
private lemma sift_727_26 : sift 727 primes26 = 541 := by decide +kernel
private lemma sift_73519_25 : sift 73519 primes25 = 51921 :=
  sift_join (q := 101) (by decide) sift_73519_26 sift_727_26
private lemma sift_757_25 : sift 757 primes25 = 558 := by decide +kernel
private lemma sift_73519_24 : sift 73519 primes24 = 51363 :=
  sift_join (q := 97) (by decide) sift_73519_25 sift_757_25
private lemma sift_826_24 : sift 826 primes24 = 596 := by decide +kernel
private lemma sift_73519_23 : sift 73519 primes23 = 50767 :=
  sift_join (q := 89) (by decide) sift_73519_24 sift_826_24
private lemma sift_885_23 : sift 885 primes23 = 630 := by decide +kernel
private lemma sift_73519_22 : sift 73519 primes22 = 50137 :=
  sift_join (q := 83) (by decide) sift_73519_23 sift_885_23
private lemma sift_930_22 : sift 930 primes22 = 645 := by decide +kernel
private lemma sift_73519_21 : sift 73519 primes21 = 49492 :=
  sift_join (q := 79) (by decide) sift_73519_22 sift_930_22
private lemma sift_1007_21 : sift 1007 primes21 = 682 := by decide +kernel
private lemma sift_73519_20 : sift 73519 primes20 = 48810 :=
  sift_join (q := 73) (by decide) sift_73519_21 sift_1007_21
private lemma sift_1035_20 : sift 1035 primes20 = 688 := by decide +kernel
private lemma sift_73519_19 : sift 73519 primes19 = 48122 :=
  sift_join (q := 71) (by decide) sift_73519_20 sift_1035_20
private lemma sift_1097_19 : sift 1097 primes19 = 710 := by decide +kernel
private lemma sift_73519_18 : sift 73519 primes18 = 47412 :=
  sift_join (q := 67) (by decide) sift_73519_19 sift_1097_19
private lemma sift_1205_18 : sift 1205 primes18 = 752 := by decide +kernel
private lemma sift_73519_17 : sift 73519 primes17 = 46660 :=
  sift_join (q := 61) (by decide) sift_73519_18 sift_1205_18
private lemma sift_1246_17 : sift 1246 primes17 = 759 := by decide +kernel
private lemma sift_73519_16 : sift 73519 primes16 = 45901 :=
  sift_join (q := 59) (by decide) sift_73519_17 sift_1246_17
private lemma sift_1387_16 : sift 1387 primes16 = 820 := by decide +kernel
private lemma sift_73519_15 : sift 73519 primes15 = 45081 :=
  sift_join (q := 53) (by decide) sift_73519_16 sift_1387_16
private lemma sift_1564_15 : sift 1564 primes15 = 890 := by decide +kernel
private lemma sift_73519_14 : sift 73519 primes14 = 44191 :=
  sift_join (q := 47) (by decide) sift_73519_15 sift_1564_15
private lemma sift_1709_14 : sift 1709 primes14 = 931 := by decide +kernel
private lemma sift_73519_13 : sift 73519 primes13 = 43260 :=
  sift_join (q := 43) (by decide) sift_73519_14 sift_1709_14
private lemma sift_1793_13 : sift 1793 primes13 = 932 := by decide +kernel
private lemma sift_73519_12 : sift 73519 primes12 = 42328 :=
  sift_join (q := 41) (by decide) sift_73519_13 sift_1793_13
private lemma sift_1987_12 : sift 1987 primes12 = 981 := by decide +kernel
private lemma sift_73519_11 : sift 73519 primes11 = 41347 :=
  sift_join (q := 37) (by decide) sift_73519_12 sift_1987_12
private lemma sift_2371_11 : sift 2371 primes11 = 1105 := by decide +kernel
private lemma sift_73519_10 : sift 73519 primes10 = 40242 :=
  sift_join (q := 31) (by decide) sift_73519_11 sift_2371_11
private lemma sift_2535_10 : sift 2535 primes10 = 1113 := by decide +kernel
private lemma sift_73519_9 : sift 73519 primes9 = 39129 :=
  sift_join (q := 29) (by decide) sift_73519_10 sift_2535_10
private lemma sift_3196_9 : sift 3196 primes9 = 1326 := by decide +kernel
private lemma sift_73519_8 : sift 73519 primes8 = 37803 :=
  sift_join (q := 23) (by decide) sift_73519_9 sift_3196_9
private lemma sift_3869_8 : sift 3869 primes8 = 1509 := by decide +kernel
private lemma sift_73519_7 : sift 73519 primes7 = 36294 :=
  sift_join (q := 19) (by decide) sift_73519_8 sift_3869_8
private lemma sift_4324_7 : sift 4324 primes7 = 1573 := by decide +kernel
private lemma sift_73519_6 : sift 73519 primes6 = 34721 :=
  sift_join (q := 17) (by decide) sift_73519_7 sift_4324_7
private lemma sift_5655_8 : sift 5655 primes8 = 2276 := by decide +kernel
private lemma sift_297_8 : sift 297 primes8 = 155 := by decide +kernel
private lemma sift_5655_7 : sift 5655 primes7 = 2121 :=
  sift_join (q := 19) (by decide) sift_5655_8 sift_297_8
private lemma sift_332_7 : sift 332 primes7 = 149 := by decide +kernel
private lemma sift_5655_6 : sift 5655 primes6 = 1972 :=
  sift_join (q := 17) (by decide) sift_5655_7 sift_332_7
private lemma sift_73519_5 : sift 73519 primes5 = 32749 :=
  sift_join (q := 13) (by decide) sift_73519_6 sift_5655_6
private lemma sift_6683_9 : sift 6683 primes9 = 2906 := by decide +kernel
private lemma sift_290_9 : sift 290 primes9 = 165 := by decide +kernel
private lemma sift_6683_8 : sift 6683 primes8 = 2741 :=
  sift_join (q := 23) (by decide) sift_6683_9 sift_290_9
private lemma sift_351_8 : sift 351 primes8 = 173 := by decide +kernel
private lemma sift_6683_7 : sift 6683 primes7 = 2568 :=
  sift_join (q := 19) (by decide) sift_6683_8 sift_351_8
private lemma sift_393_7 : sift 393 primes7 = 167 := by decide +kernel
private lemma sift_6683_6 : sift 6683 primes6 = 2401 :=
  sift_join (q := 17) (by decide) sift_6683_7 sift_393_7
private lemma sift_514_6 : sift 514 primes6 = 169 := by decide +kernel
private lemma sift_6683_5 : sift 6683 primes5 = 2232 :=
  sift_join (q := 13) (by decide) sift_6683_6 sift_514_6
private lemma sift_73519_4 : sift 73519 primes4 = 30517 :=
  sift_join (q := 11) (by decide) sift_73519_5 sift_6683_5
private lemma sift_10502_13 : sift 10502 primes13 = 5525 := by decide +kernel
private lemma sift_256_13 : sift 256 primes13 = 180 := by decide +kernel
private lemma sift_10502_12 : sift 10502 primes12 = 5345 :=
  sift_join (q := 41) (by decide) sift_10502_13 sift_256_13
private lemma sift_283_12 : sift 283 primes12 = 186 := by decide +kernel
private lemma sift_10502_11 : sift 10502 primes11 = 5159 :=
  sift_join (q := 37) (by decide) sift_10502_12 sift_283_12
private lemma sift_338_11 : sift 338 primes11 = 203 := by decide +kernel
private lemma sift_10502_10 : sift 10502 primes10 = 4956 :=
  sift_join (q := 31) (by decide) sift_10502_11 sift_338_11
private lemma sift_362_10 : sift 362 primes10 = 204 := by decide +kernel
private lemma sift_10502_9 : sift 10502 primes9 = 4752 :=
  sift_join (q := 29) (by decide) sift_10502_10 sift_362_10
private lemma sift_456_9 : sift 456 primes9 = 224 := by decide +kernel
private lemma sift_10502_8 : sift 10502 primes8 = 4528 :=
  sift_join (q := 23) (by decide) sift_10502_9 sift_456_9
private lemma sift_552_8 : sift 552 primes8 = 231 := by decide +kernel
private lemma sift_10502_7 : sift 10502 primes7 = 4297 :=
  sift_join (q := 19) (by decide) sift_10502_8 sift_552_8
private lemma sift_617_7 : sift 617 primes7 = 221 := by decide +kernel
private lemma sift_10502_6 : sift 10502 primes6 = 4076 :=
  sift_join (q := 17) (by decide) sift_10502_7 sift_617_7
private lemma sift_807_6 : sift 807 primes6 = 245 := by decide +kernel
private lemma sift_10502_5 : sift 10502 primes5 = 3831 :=
  sift_join (q := 13) (by decide) sift_10502_6 sift_807_6
private lemma sift_954_5 : sift 954 primes5 = 238 := by decide +kernel
private lemma sift_10502_4 : sift 10502 primes4 = 3593 :=
  sift_join (q := 11) (by decide) sift_10502_5 sift_954_5
private lemma sift_73519_3 : sift 73519 primes3 = 26924 :=
  sift_join (q := 7) (by decide) sift_73519_4 sift_10502_4
private lemma sift_367596_2 : sift 367596 primes2 = 102216 :=
  sift_join (q := 5) (by decide) sift_367596_3 sift_73519_3
private lemma sift_122532_54 : sift 122532 primes54 = 105679 := by decide +kernel
private lemma sift_488_54 : sift 488 primes54 = 449 := by decide +kernel
private lemma sift_122532_53 : sift 122532 primes53 = 105230 :=
  sift_join (q := 251) (by decide) sift_122532_54 sift_488_54
private lemma sift_508_53 : sift 508 primes53 = 464 := by decide +kernel
private lemma sift_122532_52 : sift 122532 primes52 = 104766 :=
  sift_join (q := 241) (by decide) sift_122532_53 sift_508_53
private lemma sift_512_52 : sift 512 primes52 = 465 := by decide +kernel
private lemma sift_122532_51 : sift 122532 primes51 = 104301 :=
  sift_join (q := 239) (by decide) sift_122532_52 sift_512_52
private lemma sift_525_51 : sift 525 primes51 = 473 := by decide +kernel
private lemma sift_122532_50 : sift 122532 primes50 = 103828 :=
  sift_join (q := 233) (by decide) sift_122532_51 sift_525_51
private lemma sift_535_50 : sift 535 primes50 = 480 := by decide +kernel
private lemma sift_122532_49 : sift 122532 primes49 = 103348 :=
  sift_join (q := 229) (by decide) sift_122532_50 sift_535_50
private lemma sift_539_49 : sift 539 primes49 = 481 := by decide +kernel
private lemma sift_122532_48 : sift 122532 primes48 = 102867 :=
  sift_join (q := 227) (by decide) sift_122532_49 sift_539_49
private lemma sift_549_48 : sift 549 primes48 = 486 := by decide +kernel
private lemma sift_122532_47 : sift 122532 primes47 = 102381 :=
  sift_join (q := 223) (by decide) sift_122532_48 sift_549_48
private lemma sift_580_47 : sift 580 primes47 = 507 := by decide +kernel
private lemma sift_122532_46 : sift 122532 primes46 = 101874 :=
  sift_join (q := 211) (by decide) sift_122532_47 sift_580_47
private lemma sift_615_46 : sift 615 primes46 = 534 := by decide +kernel
private lemma sift_122532_45 : sift 122532 primes45 = 101340 :=
  sift_join (q := 199) (by decide) sift_122532_46 sift_615_46
private lemma sift_621_45 : sift 621 primes45 = 537 := by decide +kernel
private lemma sift_122532_44 : sift 122532 primes44 = 100803 :=
  sift_join (q := 197) (by decide) sift_122532_45 sift_621_45
private lemma sift_634_44 : sift 634 primes44 = 543 := by decide +kernel
private lemma sift_122532_43 : sift 122532 primes43 = 100260 :=
  sift_join (q := 193) (by decide) sift_122532_44 sift_634_44
private lemma sift_641_43 : sift 641 primes43 = 547 := by decide +kernel
private lemma sift_122532_42 : sift 122532 primes42 = 99713 :=
  sift_join (q := 191) (by decide) sift_122532_43 sift_641_43
private lemma sift_676_42 : sift 676 primes42 = 576 := by decide +kernel
private lemma sift_122532_41 : sift 122532 primes41 = 99137 :=
  sift_join (q := 181) (by decide) sift_122532_42 sift_676_42
private lemma sift_684_41 : sift 684 primes41 = 580 := by decide +kernel
private lemma sift_122532_40 : sift 122532 primes40 = 98557 :=
  sift_join (q := 179) (by decide) sift_122532_41 sift_684_41
private lemma sift_708_40 : sift 708 primes40 = 596 := by decide +kernel
private lemma sift_122532_39 : sift 122532 primes39 = 97961 :=
  sift_join (q := 173) (by decide) sift_122532_40 sift_708_40
private lemma sift_733_39 : sift 733 primes39 = 612 := by decide +kernel
private lemma sift_122532_38 : sift 122532 primes38 = 97349 :=
  sift_join (q := 167) (by decide) sift_122532_39 sift_733_39
private lemma sift_751_38 : sift 751 primes38 = 624 := by decide +kernel
private lemma sift_122532_37 : sift 122532 primes37 = 96725 :=
  sift_join (q := 163) (by decide) sift_122532_38 sift_751_38
private lemma sift_780_37 : sift 780 primes37 = 642 := by decide +kernel
private lemma sift_122532_36 : sift 122532 primes36 = 96083 :=
  sift_join (q := 157) (by decide) sift_122532_37 sift_780_37
private lemma sift_811_36 : sift 811 primes36 = 662 := by decide +kernel
private lemma sift_122532_35 : sift 122532 primes35 = 95421 :=
  sift_join (q := 151) (by decide) sift_122532_36 sift_811_36
private lemma sift_822_35 : sift 822 primes35 = 665 := by decide +kernel
private lemma sift_122532_34 : sift 122532 primes34 = 94756 :=
  sift_join (q := 149) (by decide) sift_122532_35 sift_822_35
private lemma sift_881_34 : sift 881 primes34 = 707 := by decide +kernel
private lemma sift_122532_33 : sift 122532 primes33 = 94049 :=
  sift_join (q := 139) (by decide) sift_122532_34 sift_881_34
private lemma sift_894_33 : sift 894 primes33 = 711 := by decide +kernel
private lemma sift_122532_32 : sift 122532 primes32 = 93338 :=
  sift_join (q := 137) (by decide) sift_122532_33 sift_894_33
private lemma sift_935_32 : sift 935 primes32 = 733 := by decide +kernel
private lemma sift_122532_31 : sift 122532 primes31 = 92605 :=
  sift_join (q := 131) (by decide) sift_122532_32 sift_935_32
private lemma sift_964_31 : sift 964 primes31 = 747 := by decide +kernel
private lemma sift_122532_30 : sift 122532 primes30 = 91858 :=
  sift_join (q := 127) (by decide) sift_122532_31 sift_964_31
private lemma sift_1084_30 : sift 1084 primes30 = 828 := by decide +kernel
private lemma sift_122532_29 : sift 122532 primes29 = 91030 :=
  sift_join (q := 113) (by decide) sift_122532_30 sift_1084_30
private lemma sift_1124_29 : sift 1124 primes29 = 848 := by decide +kernel
private lemma sift_122532_28 : sift 122532 primes28 = 90182 :=
  sift_join (q := 109) (by decide) sift_122532_29 sift_1124_29
private lemma sift_1145_28 : sift 1145 primes28 = 849 := by decide +kernel
private lemma sift_122532_27 : sift 122532 primes27 = 89333 :=
  sift_join (q := 107) (by decide) sift_122532_28 sift_1145_28
private lemma sift_1189_27 : sift 1189 primes27 = 870 := by decide +kernel
private lemma sift_122532_26 : sift 122532 primes26 = 88463 :=
  sift_join (q := 103) (by decide) sift_122532_27 sift_1189_27
private lemma sift_1213_26 : sift 1213 primes26 = 872 := by decide +kernel
private lemma sift_122532_25 : sift 122532 primes25 = 87591 :=
  sift_join (q := 101) (by decide) sift_122532_26 sift_1213_26
private lemma sift_1263_25 : sift 1263 primes25 = 897 := by decide +kernel
private lemma sift_122532_24 : sift 122532 primes24 = 86694 :=
  sift_join (q := 97) (by decide) sift_122532_25 sift_1263_25
private lemma sift_1376_24 : sift 1376 primes24 = 964 := by decide +kernel
private lemma sift_122532_23 : sift 122532 primes23 = 85730 :=
  sift_join (q := 89) (by decide) sift_122532_24 sift_1376_24
private lemma sift_1476_23 : sift 1476 primes23 = 1014 := by decide +kernel
private lemma sift_122532_22 : sift 122532 primes22 = 84716 :=
  sift_join (q := 83) (by decide) sift_122532_23 sift_1476_23
private lemma sift_1551_22 : sift 1551 primes22 = 1048 := by decide +kernel
private lemma sift_122532_21 : sift 122532 primes21 = 83668 :=
  sift_join (q := 79) (by decide) sift_122532_22 sift_1551_22
private lemma sift_1678_21 : sift 1678 primes21 = 1107 := by decide +kernel
private lemma sift_122532_20 : sift 122532 primes20 = 82561 :=
  sift_join (q := 73) (by decide) sift_122532_21 sift_1678_21
private lemma sift_1725_20 : sift 1725 primes20 = 1115 := by decide +kernel
private lemma sift_122532_19 : sift 122532 primes19 = 81446 :=
  sift_join (q := 71) (by decide) sift_122532_20 sift_1725_20
private lemma sift_1828_19 : sift 1828 primes19 = 1148 := by decide +kernel
private lemma sift_122532_18 : sift 122532 primes18 = 80298 :=
  sift_join (q := 67) (by decide) sift_122532_19 sift_1828_19
private lemma sift_2008_18 : sift 2008 primes18 = 1229 := by decide +kernel
private lemma sift_122532_17 : sift 122532 primes17 = 79069 :=
  sift_join (q := 61) (by decide) sift_122532_18 sift_2008_18
private lemma sift_2076_17 : sift 2076 primes17 = 1239 := by decide +kernel
private lemma sift_122532_16 : sift 122532 primes16 = 77830 :=
  sift_join (q := 59) (by decide) sift_122532_17 sift_2076_17
private lemma sift_2311_16 : sift 2311 primes16 = 1336 := by decide +kernel
private lemma sift_122532_15 : sift 122532 primes15 = 76494 :=
  sift_join (q := 53) (by decide) sift_122532_16 sift_2311_16
private lemma sift_2607_15 : sift 2607 primes15 = 1450 := by decide +kernel
private lemma sift_122532_14 : sift 122532 primes14 = 75044 :=
  sift_join (q := 47) (by decide) sift_122532_15 sift_2607_15
private lemma sift_2849_14 : sift 2849 primes14 = 1520 := by decide +kernel
private lemma sift_122532_13 : sift 122532 primes13 = 73524 :=
  sift_join (q := 43) (by decide) sift_122532_14 sift_2849_14
private lemma sift_2988_13 : sift 2988 primes13 = 1530 := by decide +kernel
private lemma sift_122532_12 : sift 122532 primes12 = 71994 :=
  sift_join (q := 41) (by decide) sift_122532_13 sift_2988_13
private lemma sift_3311_12 : sift 3311 primes12 = 1624 := by decide +kernel
private lemma sift_122532_11 : sift 122532 primes11 = 70370 :=
  sift_join (q := 37) (by decide) sift_122532_12 sift_3311_12
private lemma sift_3952_11 : sift 3952 primes11 = 1854 := by decide +kernel
private lemma sift_122532_10 : sift 122532 primes10 = 68516 :=
  sift_join (q := 31) (by decide) sift_122532_11 sift_3952_11
private lemma sift_4225_10 : sift 4225 primes10 = 1878 := by decide +kernel
private lemma sift_122532_9 : sift 122532 primes9 = 66638 :=
  sift_join (q := 29) (by decide) sift_122532_10 sift_4225_10
private lemma sift_5327_9 : sift 5327 primes9 = 2277 := by decide +kernel
private lemma sift_122532_8 : sift 122532 primes8 = 64361 :=
  sift_join (q := 23) (by decide) sift_122532_9 sift_5327_9
private lemma sift_6449_9 : sift 6449 primes9 = 2794 := by decide +kernel
private lemma sift_280_9 : sift 280 primes9 = 161 := by decide +kernel
private lemma sift_6449_8 : sift 6449 primes8 = 2633 :=
  sift_join (q := 23) (by decide) sift_6449_9 sift_280_9
private lemma sift_122532_7 : sift 122532 primes7 = 61728 :=
  sift_join (q := 19) (by decide) sift_122532_8 sift_6449_8
private lemma sift_7207_10 : sift 7207 primes10 = 3304 := by decide +kernel
private lemma sift_248_10 : sift 248 primes10 = 155 := by decide +kernel
private lemma sift_7207_9 : sift 7207 primes9 = 3149 :=
  sift_join (q := 29) (by decide) sift_7207_10 sift_248_10
private lemma sift_313_9 : sift 313 primes9 = 173 := by decide +kernel
private lemma sift_7207_8 : sift 7207 primes8 = 2976 :=
  sift_join (q := 23) (by decide) sift_7207_9 sift_313_9
private lemma sift_379_8 : sift 379 primes8 = 182 := by decide +kernel
private lemma sift_7207_7 : sift 7207 primes7 = 2794 :=
  sift_join (q := 19) (by decide) sift_7207_8 sift_379_8
private lemma sift_122532_6 : sift 122532 primes6 = 58934 :=
  sift_join (q := 17) (by decide) sift_122532_7 sift_7207_7
private lemma sift_9425_12 : sift 9425 primes12 = 4768 := by decide +kernel
private lemma sift_254_12 : sift 254 primes12 = 172 := by decide +kernel
private lemma sift_9425_11 : sift 9425 primes11 = 4596 :=
  sift_join (q := 37) (by decide) sift_9425_12 sift_254_12
private lemma sift_304_11 : sift 304 primes11 = 189 := by decide +kernel
private lemma sift_9425_10 : sift 9425 primes10 = 4407 :=
  sift_join (q := 31) (by decide) sift_9425_11 sift_304_11
private lemma sift_325_10 : sift 325 primes10 = 190 := by decide +kernel
private lemma sift_9425_9 : sift 9425 primes9 = 4217 :=
  sift_join (q := 29) (by decide) sift_9425_10 sift_325_10
private lemma sift_409_9 : sift 409 primes9 = 209 := by decide +kernel
private lemma sift_9425_8 : sift 9425 primes8 = 4008 :=
  sift_join (q := 23) (by decide) sift_9425_9 sift_409_9
private lemma sift_496_8 : sift 496 primes8 = 216 := by decide +kernel
private lemma sift_9425_7 : sift 9425 primes7 = 3792 :=
  sift_join (q := 19) (by decide) sift_9425_8 sift_496_8
private lemma sift_554_7 : sift 554 primes7 = 204 := by decide +kernel
private lemma sift_9425_6 : sift 9425 primes6 = 3588 :=
  sift_join (q := 17) (by decide) sift_9425_7 sift_554_7
private lemma sift_122532_5 : sift 122532 primes5 = 55346 :=
  sift_join (q := 13) (by decide) sift_122532_6 sift_9425_6
private lemma sift_11139_13 : sift 11139 primes13 = 5871 := by decide +kernel
private lemma sift_271_13 : sift 271 primes13 = 186 := by decide +kernel
private lemma sift_11139_12 : sift 11139 primes12 = 5685 :=
  sift_join (q := 41) (by decide) sift_11139_13 sift_271_13
private lemma sift_301_12 : sift 301 primes12 = 196 := by decide +kernel
private lemma sift_11139_11 : sift 11139 primes11 = 5489 :=
  sift_join (q := 37) (by decide) sift_11139_12 sift_301_12
private lemma sift_359_11 : sift 359 primes11 = 213 := by decide +kernel
private lemma sift_11139_10 : sift 11139 primes10 = 5276 :=
  sift_join (q := 31) (by decide) sift_11139_11 sift_359_11
private lemma sift_384_10 : sift 384 primes10 = 213 := by decide +kernel
private lemma sift_11139_9 : sift 11139 primes9 = 5063 :=
  sift_join (q := 29) (by decide) sift_11139_10 sift_384_10
private lemma sift_484_9 : sift 484 primes9 = 233 := by decide +kernel
private lemma sift_11139_8 : sift 11139 primes8 = 4830 :=
  sift_join (q := 23) (by decide) sift_11139_9 sift_484_9
private lemma sift_586_8 : sift 586 primes8 = 239 := by decide +kernel
private lemma sift_11139_7 : sift 11139 primes7 = 4591 :=
  sift_join (q := 19) (by decide) sift_11139_8 sift_586_8
private lemma sift_655_7 : sift 655 primes7 = 234 := by decide +kernel
private lemma sift_11139_6 : sift 11139 primes6 = 4357 :=
  sift_join (q := 17) (by decide) sift_11139_7 sift_655_7
private lemma sift_856_6 : sift 856 primes6 = 260 := by decide +kernel
private lemma sift_11139_5 : sift 11139 primes5 = 4097 :=
  sift_join (q := 13) (by decide) sift_11139_6 sift_856_6
private lemma sift_122532_4 : sift 122532 primes4 = 51249 :=
  sift_join (q := 11) (by decide) sift_122532_5 sift_11139_5
private lemma sift_17504_18 : sift 17504 primes18 = 10668 := by decide +kernel
private lemma sift_286_18 : sift 286 primes18 = 219 := by decide +kernel
private lemma sift_17504_17 : sift 17504 primes17 = 10449 :=
  sift_join (q := 61) (by decide) sift_17504_18 sift_286_18
private lemma sift_296_17 : sift 296 primes17 = 222 := by decide +kernel
private lemma sift_17504_16 : sift 17504 primes16 = 10227 :=
  sift_join (q := 59) (by decide) sift_17504_17 sift_296_17
private lemma sift_330_16 : sift 330 primes16 = 237 := by decide +kernel
private lemma sift_17504_15 : sift 17504 primes15 = 9990 :=
  sift_join (q := 53) (by decide) sift_17504_16 sift_330_16
private lemma sift_372_15 : sift 372 primes15 = 253 := by decide +kernel
private lemma sift_17504_14 : sift 17504 primes14 = 9737 :=
  sift_join (q := 47) (by decide) sift_17504_15 sift_372_15
private lemma sift_407_14 : sift 407 primes14 = 264 := by decide +kernel
private lemma sift_17504_13 : sift 17504 primes13 = 9473 :=
  sift_join (q := 43) (by decide) sift_17504_14 sift_407_14
private lemma sift_426_13 : sift 426 primes13 = 262 := by decide +kernel
private lemma sift_17504_12 : sift 17504 primes12 = 9211 :=
  sift_join (q := 41) (by decide) sift_17504_13 sift_426_13
private lemma sift_473_12 : sift 473 primes12 = 271 := by decide +kernel
private lemma sift_17504_11 : sift 17504 primes11 = 8940 :=
  sift_join (q := 37) (by decide) sift_17504_12 sift_473_12
private lemma sift_564_11 : sift 564 primes11 = 294 := by decide +kernel
private lemma sift_17504_10 : sift 17504 primes10 = 8646 :=
  sift_join (q := 31) (by decide) sift_17504_11 sift_564_11
private lemma sift_603_10 : sift 603 primes10 = 289 := by decide +kernel
private lemma sift_17504_9 : sift 17504 primes9 = 8357 :=
  sift_join (q := 29) (by decide) sift_17504_10 sift_603_10
private lemma sift_761_9 : sift 761 primes9 = 338 := by decide +kernel
private lemma sift_17504_8 : sift 17504 primes8 = 8019 :=
  sift_join (q := 23) (by decide) sift_17504_9 sift_761_9
private lemma sift_921_8 : sift 921 primes8 = 362 := by decide +kernel
private lemma sift_17504_7 : sift 17504 primes7 = 7657 :=
  sift_join (q := 19) (by decide) sift_17504_8 sift_921_8
private lemma sift_1029_7 : sift 1029 primes7 = 355 := by decide +kernel
private lemma sift_17504_6 : sift 17504 primes6 = 7302 :=
  sift_join (q := 17) (by decide) sift_17504_7 sift_1029_7
private lemma sift_1346_6 : sift 1346 primes6 = 402 := by decide +kernel
private lemma sift_17504_5 : sift 17504 primes5 = 6900 :=
  sift_join (q := 13) (by decide) sift_17504_6 sift_1346_6
private lemma sift_1591_5 : sift 1591 primes5 = 407 := by decide +kernel
private lemma sift_17504_4 : sift 17504 primes4 = 6493 :=
  sift_join (q := 11) (by decide) sift_17504_5 sift_1591_5
private lemma sift_122532_3 : sift 122532 primes3 = 44756 :=
  sift_join (q := 7) (by decide) sift_122532_4 sift_17504_4
private lemma sift_24506_22 : sift 24506 primes22 = 16151 := by decide +kernel
private lemma sift_310_22 : sift 310 primes22 = 250 := by decide +kernel
private lemma sift_24506_21 : sift 24506 primes21 = 15901 :=
  sift_join (q := 79) (by decide) sift_24506_22 sift_310_22
private lemma sift_335_21 : sift 335 primes21 = 261 := by decide +kernel
private lemma sift_24506_20 : sift 24506 primes20 = 15640 :=
  sift_join (q := 73) (by decide) sift_24506_21 sift_335_21
private lemma sift_345_20 : sift 345 primes20 = 265 := by decide +kernel
private lemma sift_24506_19 : sift 24506 primes19 = 15375 :=
  sift_join (q := 71) (by decide) sift_24506_20 sift_345_20
private lemma sift_365_19 : sift 365 primes19 = 271 := by decide +kernel
private lemma sift_24506_18 : sift 24506 primes18 = 15104 :=
  sift_join (q := 67) (by decide) sift_24506_19 sift_365_19
private lemma sift_401_18 : sift 401 primes18 = 287 := by decide +kernel
private lemma sift_24506_17 : sift 24506 primes17 = 14817 :=
  sift_join (q := 61) (by decide) sift_24506_18 sift_401_18
private lemma sift_415_17 : sift 415 primes17 = 289 := by decide +kernel
private lemma sift_24506_16 : sift 24506 primes16 = 14528 :=
  sift_join (q := 59) (by decide) sift_24506_17 sift_415_17
private lemma sift_462_16 : sift 462 primes16 = 306 := by decide +kernel
private lemma sift_24506_15 : sift 24506 primes15 = 14222 :=
  sift_join (q := 53) (by decide) sift_24506_16 sift_462_16
private lemma sift_521_15 : sift 521 primes15 = 327 := by decide +kernel
private lemma sift_24506_14 : sift 24506 primes14 = 13895 :=
  sift_join (q := 47) (by decide) sift_24506_15 sift_521_15
private lemma sift_569_14 : sift 569 primes14 = 336 := by decide +kernel
private lemma sift_24506_13 : sift 24506 primes13 = 13559 :=
  sift_join (q := 43) (by decide) sift_24506_14 sift_569_14
private lemma sift_597_13 : sift 597 primes13 = 336 := by decide +kernel
private lemma sift_24506_12 : sift 24506 primes12 = 13223 :=
  sift_join (q := 41) (by decide) sift_24506_13 sift_597_13
private lemma sift_662_12 : sift 662 primes12 = 356 := by decide +kernel
private lemma sift_24506_11 : sift 24506 primes11 = 12867 :=
  sift_join (q := 37) (by decide) sift_24506_12 sift_662_12
private lemma sift_790_11 : sift 790 primes11 = 399 := by decide +kernel
private lemma sift_24506_10 : sift 24506 primes10 = 12468 :=
  sift_join (q := 31) (by decide) sift_24506_11 sift_790_11
private lemma sift_845_10 : sift 845 primes10 = 398 := by decide +kernel
private lemma sift_24506_9 : sift 24506 primes9 = 12070 :=
  sift_join (q := 29) (by decide) sift_24506_10 sift_845_10
private lemma sift_1065_9 : sift 1065 primes9 = 454 := by decide +kernel
private lemma sift_24506_8 : sift 24506 primes8 = 11616 :=
  sift_join (q := 23) (by decide) sift_24506_9 sift_1065_9
private lemma sift_1289_8 : sift 1289 primes8 = 490 := by decide +kernel
private lemma sift_24506_7 : sift 24506 primes7 = 11126 :=
  sift_join (q := 19) (by decide) sift_24506_8 sift_1289_8
private lemma sift_1441_7 : sift 1441 primes7 = 489 := by decide +kernel
private lemma sift_24506_6 : sift 24506 primes6 = 10637 :=
  sift_join (q := 17) (by decide) sift_24506_7 sift_1441_7
private lemma sift_1885_6 : sift 1885 primes6 = 569 := by decide +kernel
private lemma sift_24506_5 : sift 24506 primes5 = 10068 :=
  sift_join (q := 13) (by decide) sift_24506_6 sift_1885_6
private lemma sift_2227_5 : sift 2227 primes5 = 596 := by decide +kernel
private lemma sift_24506_4 : sift 24506 primes4 = 9472 :=
  sift_join (q := 11) (by decide) sift_24506_5 sift_2227_5
private lemma sift_3500_5 : sift 3500 primes5 = 1017 := by decide +kernel
private lemma sift_318_5 : sift 318 primes5 = 106 := by decide +kernel
private lemma sift_3500_4 : sift 3500 primes4 = 911 :=
  sift_join (q := 11) (by decide) sift_3500_5 sift_318_5
private lemma sift_24506_3 : sift 24506 primes3 = 8561 :=
  sift_join (q := 7) (by decide) sift_24506_4 sift_3500_4
private lemma sift_122532_2 : sift 122532 primes2 = 36195 :=
  sift_join (q := 5) (by decide) sift_122532_3 sift_24506_3
private lemma sift_367596_1 : sift 367596 primes1 = 66021 :=
  sift_join (q := 3) (by decide) sift_367596_2 sift_122532_2
private lemma sift_183798_66 : sift 183798 primes66 = 166103 := by decide +kernel
private lemma sift_579_66 : sift 579 primes66 = 539 := by decide +kernel
private lemma sift_183798_65 : sift 183798 primes65 = 165564 :=
  sift_join (q := 317) (by decide) sift_183798_66 sift_579_66
private lemma sift_587_65 : sift 587 primes65 = 545 := by decide +kernel
private lemma sift_183798_64 : sift 183798 primes64 = 165019 :=
  sift_join (q := 313) (by decide) sift_183798_65 sift_587_65
private lemma sift_590_64 : sift 590 primes64 = 547 := by decide +kernel
private lemma sift_183798_63 : sift 183798 primes63 = 164472 :=
  sift_join (q := 311) (by decide) sift_183798_64 sift_590_64
private lemma sift_598_63 : sift 598 primes63 = 553 := by decide +kernel
private lemma sift_183798_62 : sift 183798 primes62 = 163919 :=
  sift_join (q := 307) (by decide) sift_183798_63 sift_598_63
private lemma sift_627_62 : sift 627 primes62 = 576 := by decide +kernel
private lemma sift_183798_61 : sift 183798 primes61 = 163343 :=
  sift_join (q := 293) (by decide) sift_183798_62 sift_627_62
private lemma sift_649_61 : sift 649 primes61 = 595 := by decide +kernel
private lemma sift_183798_60 : sift 183798 primes60 = 162748 :=
  sift_join (q := 283) (by decide) sift_183798_61 sift_649_61
private lemma sift_654_60 : sift 654 primes60 = 598 := by decide +kernel
private lemma sift_183798_59 : sift 183798 primes59 = 162150 :=
  sift_join (q := 281) (by decide) sift_183798_60 sift_654_60
private lemma sift_663_59 : sift 663 primes59 = 604 := by decide +kernel
private lemma sift_183798_58 : sift 183798 primes58 = 161546 :=
  sift_join (q := 277) (by decide) sift_183798_59 sift_663_59
private lemma sift_678_58 : sift 678 primes58 = 616 := by decide +kernel
private lemma sift_183798_57 : sift 183798 primes57 = 160930 :=
  sift_join (q := 271) (by decide) sift_183798_58 sift_678_58
private lemma sift_683_57 : sift 683 primes57 = 619 := by decide +kernel
private lemma sift_183798_56 : sift 183798 primes56 = 160311 :=
  sift_join (q := 269) (by decide) sift_183798_57 sift_683_57
private lemma sift_698_56 : sift 698 primes56 = 630 := by decide +kernel
private lemma sift_183798_55 : sift 183798 primes55 = 159681 :=
  sift_join (q := 263) (by decide) sift_183798_56 sift_698_56
private lemma sift_715_55 : sift 715 primes55 = 644 := by decide +kernel
private lemma sift_183798_54 : sift 183798 primes54 = 159037 :=
  sift_join (q := 257) (by decide) sift_183798_55 sift_715_55
private lemma sift_732_54 : sift 732 primes54 = 658 := by decide +kernel
private lemma sift_183798_53 : sift 183798 primes53 = 158379 :=
  sift_join (q := 251) (by decide) sift_183798_54 sift_732_54
private lemma sift_762_53 : sift 762 primes53 = 682 := by decide +kernel
private lemma sift_183798_52 : sift 183798 primes52 = 157697 :=
  sift_join (q := 241) (by decide) sift_183798_53 sift_762_53
private lemma sift_769_52 : sift 769 primes52 = 685 := by decide +kernel
private lemma sift_183798_51 : sift 183798 primes51 = 157012 :=
  sift_join (q := 239) (by decide) sift_183798_52 sift_769_52
private lemma sift_788_51 : sift 788 primes51 = 699 := by decide +kernel
private lemma sift_183798_50 : sift 183798 primes50 = 156313 :=
  sift_join (q := 233) (by decide) sift_183798_51 sift_788_51
private lemma sift_802_50 : sift 802 primes50 = 707 := by decide +kernel
private lemma sift_183798_49 : sift 183798 primes49 = 155606 :=
  sift_join (q := 229) (by decide) sift_183798_50 sift_802_50
private lemma sift_809_49 : sift 809 primes49 = 710 := by decide +kernel
private lemma sift_183798_48 : sift 183798 primes48 = 154896 :=
  sift_join (q := 227) (by decide) sift_183798_49 sift_809_49
private lemma sift_824_48 : sift 824 primes48 = 720 := by decide +kernel
private lemma sift_183798_47 : sift 183798 primes47 = 154176 :=
  sift_join (q := 223) (by decide) sift_183798_48 sift_824_48
private lemma sift_871_47 : sift 871 primes47 = 757 := by decide +kernel
private lemma sift_183798_46 : sift 183798 primes46 = 153419 :=
  sift_join (q := 211) (by decide) sift_183798_47 sift_871_47
private lemma sift_923_46 : sift 923 primes46 = 795 := by decide +kernel
private lemma sift_183798_45 : sift 183798 primes45 = 152624 :=
  sift_join (q := 199) (by decide) sift_183798_46 sift_923_46
private lemma sift_932_45 : sift 932 primes45 = 798 := by decide +kernel
private lemma sift_183798_44 : sift 183798 primes44 = 151826 :=
  sift_join (q := 197) (by decide) sift_183798_45 sift_932_45
private lemma sift_952_44 : sift 952 primes44 = 810 := by decide +kernel
private lemma sift_183798_43 : sift 183798 primes43 = 151016 :=
  sift_join (q := 193) (by decide) sift_183798_44 sift_952_44
private lemma sift_962_43 : sift 962 primes43 = 814 := by decide +kernel
private lemma sift_183798_42 : sift 183798 primes42 = 150202 :=
  sift_join (q := 191) (by decide) sift_183798_43 sift_962_43
private lemma sift_1015_42 : sift 1015 primes42 = 851 := by decide +kernel
private lemma sift_183798_41 : sift 183798 primes41 = 149351 :=
  sift_join (q := 181) (by decide) sift_183798_42 sift_1015_42
private lemma sift_1026_41 : sift 1026 primes41 = 856 := by decide +kernel
private lemma sift_183798_40 : sift 183798 primes40 = 148495 :=
  sift_join (q := 179) (by decide) sift_183798_41 sift_1026_41
private lemma sift_1062_40 : sift 1062 primes40 = 879 := by decide +kernel
private lemma sift_183798_39 : sift 183798 primes39 = 147616 :=
  sift_join (q := 173) (by decide) sift_183798_40 sift_1062_40
private lemma sift_1100_39 : sift 1100 primes39 = 904 := by decide +kernel
private lemma sift_183798_38 : sift 183798 primes38 = 146712 :=
  sift_join (q := 167) (by decide) sift_183798_39 sift_1100_39
private lemma sift_1127_38 : sift 1127 primes38 = 918 := by decide +kernel
private lemma sift_183798_37 : sift 183798 primes37 = 145794 :=
  sift_join (q := 163) (by decide) sift_183798_38 sift_1127_38
private lemma sift_1170_37 : sift 1170 primes37 = 941 := by decide +kernel
private lemma sift_183798_36 : sift 183798 primes36 = 144853 :=
  sift_join (q := 157) (by decide) sift_183798_37 sift_1170_37
private lemma sift_1217_36 : sift 1217 primes36 = 969 := by decide +kernel
private lemma sift_183798_35 : sift 183798 primes35 = 143884 :=
  sift_join (q := 151) (by decide) sift_183798_36 sift_1217_36
private lemma sift_1233_35 : sift 1233 primes35 = 975 := by decide +kernel
private lemma sift_183798_34 : sift 183798 primes34 = 142909 :=
  sift_join (q := 149) (by decide) sift_183798_35 sift_1233_35
private lemma sift_1322_34 : sift 1322 primes34 = 1040 := by decide +kernel
private lemma sift_183798_33 : sift 183798 primes33 = 141869 :=
  sift_join (q := 139) (by decide) sift_183798_34 sift_1322_34
private lemma sift_1341_33 : sift 1341 primes33 = 1044 := by decide +kernel
private lemma sift_183798_32 : sift 183798 primes32 = 140825 :=
  sift_join (q := 137) (by decide) sift_183798_33 sift_1341_33
private lemma sift_1403_32 : sift 1403 primes32 = 1076 := by decide +kernel
private lemma sift_183798_31 : sift 183798 primes31 = 139749 :=
  sift_join (q := 131) (by decide) sift_183798_32 sift_1403_32
private lemma sift_1447_31 : sift 1447 primes31 = 1100 := by decide +kernel
private lemma sift_183798_30 : sift 183798 primes30 = 138649 :=
  sift_join (q := 127) (by decide) sift_183798_31 sift_1447_31
private lemma sift_1626_30 : sift 1626 primes30 = 1223 := by decide +kernel
private lemma sift_183798_29 : sift 183798 primes29 = 137426 :=
  sift_join (q := 113) (by decide) sift_183798_30 sift_1626_30
private lemma sift_1686_29 : sift 1686 primes29 = 1250 := by decide +kernel
private lemma sift_183798_28 : sift 183798 primes28 = 136176 :=
  sift_join (q := 109) (by decide) sift_183798_29 sift_1686_29
private lemma sift_1717_28 : sift 1717 primes28 = 1258 := by decide +kernel
private lemma sift_183798_27 : sift 183798 primes27 = 134918 :=
  sift_join (q := 107) (by decide) sift_183798_28 sift_1717_28
private lemma sift_1784_27 : sift 1784 primes27 = 1288 := by decide +kernel
private lemma sift_183798_26 : sift 183798 primes26 = 133630 :=
  sift_join (q := 103) (by decide) sift_183798_27 sift_1784_27
private lemma sift_1819_26 : sift 1819 primes26 = 1291 := by decide +kernel
private lemma sift_183798_25 : sift 183798 primes25 = 132339 :=
  sift_join (q := 101) (by decide) sift_183798_26 sift_1819_26
private lemma sift_1894_25 : sift 1894 primes25 = 1330 := by decide +kernel
private lemma sift_183798_24 : sift 183798 primes24 = 131009 :=
  sift_join (q := 97) (by decide) sift_183798_25 sift_1894_25
private lemma sift_2065_24 : sift 2065 primes24 = 1425 := by decide +kernel
private lemma sift_183798_23 : sift 183798 primes23 = 129584 :=
  sift_join (q := 89) (by decide) sift_183798_24 sift_2065_24
private lemma sift_2214_23 : sift 2214 primes23 = 1503 := by decide +kernel
private lemma sift_183798_22 : sift 183798 primes22 = 128081 :=
  sift_join (q := 83) (by decide) sift_183798_23 sift_2214_23
private lemma sift_2326_22 : sift 2326 primes22 = 1545 := by decide +kernel
private lemma sift_183798_21 : sift 183798 primes21 = 126536 :=
  sift_join (q := 79) (by decide) sift_183798_22 sift_2326_22
private lemma sift_2517_21 : sift 2517 primes21 = 1634 := by decide +kernel
private lemma sift_183798_20 : sift 183798 primes20 = 124902 :=
  sift_join (q := 73) (by decide) sift_183798_21 sift_2517_21
private lemma sift_2588_20 : sift 2588 primes20 = 1646 := by decide +kernel
private lemma sift_183798_19 : sift 183798 primes19 = 123256 :=
  sift_join (q := 71) (by decide) sift_183798_20 sift_2588_20
private lemma sift_2743_19 : sift 2743 primes19 = 1707 := by decide +kernel
private lemma sift_183798_18 : sift 183798 primes18 = 121549 :=
  sift_join (q := 67) (by decide) sift_183798_19 sift_2743_19
private lemma sift_3013_18 : sift 3013 primes18 = 1823 := by decide +kernel
private lemma sift_183798_17 : sift 183798 primes17 = 119726 :=
  sift_join (q := 61) (by decide) sift_183798_18 sift_3013_18
private lemma sift_3115_17 : sift 3115 primes17 = 1832 := by decide +kernel
private lemma sift_183798_16 : sift 183798 primes16 = 117894 :=
  sift_join (q := 59) (by decide) sift_183798_17 sift_3115_17
private lemma sift_3467_16 : sift 3467 primes16 = 1979 := by decide +kernel
private lemma sift_183798_15 : sift 183798 primes15 = 115915 :=
  sift_join (q := 53) (by decide) sift_183798_16 sift_3467_16
private lemma sift_3910_15 : sift 3910 primes15 = 2159 := by decide +kernel
private lemma sift_183798_14 : sift 183798 primes14 = 113756 :=
  sift_join (q := 47) (by decide) sift_183798_15 sift_3910_15
private lemma sift_4274_14 : sift 4274 primes14 = 2275 := by decide +kernel
private lemma sift_183798_13 : sift 183798 primes13 = 111481 :=
  sift_join (q := 43) (by decide) sift_183798_14 sift_4274_14
private lemma sift_4482_13 : sift 4482 primes13 = 2298 := by decide +kernel
private lemma sift_183798_12 : sift 183798 primes12 = 109183 :=
  sift_join (q := 41) (by decide) sift_183798_13 sift_4482_13
private lemma sift_4967_12 : sift 4967 primes12 = 2453 := by decide +kernel
private lemma sift_183798_11 : sift 183798 primes11 = 106730 :=
  sift_join (q := 37) (by decide) sift_183798_12 sift_4967_12
private lemma sift_5928_11 : sift 5928 primes11 = 2817 := by decide +kernel
private lemma sift_183798_10 : sift 183798 primes10 = 103913 :=
  sift_join (q := 31) (by decide) sift_183798_11 sift_5928_11
private lemma sift_6337_10 : sift 6337 primes10 = 2880 := by decide +kernel
private lemma sift_183798_9 : sift 183798 primes9 = 101033 :=
  sift_join (q := 29) (by decide) sift_183798_10 sift_6337_10
private lemma sift_7991_10 : sift 7991 primes10 = 3689 := by decide +kernel
private lemma sift_275_10 : sift 275 primes10 = 168 := by decide +kernel
private lemma sift_7991_9 : sift 7991 primes9 = 3521 :=
  sift_join (q := 29) (by decide) sift_7991_10 sift_275_10
private lemma sift_183798_8 : sift 183798 primes8 = 97512 :=
  sift_join (q := 23) (by decide) sift_183798_9 sift_7991_9
private lemma sift_9673_12 : sift 9673 primes12 = 4903 := by decide +kernel
private lemma sift_261_12 : sift 261 primes12 = 177 := by decide +kernel
private lemma sift_9673_11 : sift 9673 primes11 = 4726 :=
  sift_join (q := 37) (by decide) sift_9673_12 sift_261_12
private lemma sift_312_11 : sift 312 primes11 = 193 := by decide +kernel
private lemma sift_9673_10 : sift 9673 primes10 = 4533 :=
  sift_join (q := 31) (by decide) sift_9673_11 sift_312_11
private lemma sift_333_10 : sift 333 primes10 = 191 := by decide +kernel
private lemma sift_9673_9 : sift 9673 primes9 = 4342 :=
  sift_join (q := 29) (by decide) sift_9673_10 sift_333_10
private lemma sift_420_9 : sift 420 primes9 = 213 := by decide +kernel
private lemma sift_9673_8 : sift 9673 primes8 = 4129 :=
  sift_join (q := 23) (by decide) sift_9673_9 sift_420_9
private lemma sift_183798_7 : sift 183798 primes7 = 93383 :=
  sift_join (q := 19) (by decide) sift_183798_8 sift_9673_8
private lemma sift_10811_13 : sift 10811 primes13 = 5690 := by decide +kernel
private lemma sift_263_13 : sift 263 primes13 = 183 := by decide +kernel
private lemma sift_10811_12 : sift 10811 primes12 = 5507 :=
  sift_join (q := 41) (by decide) sift_10811_13 sift_263_13
private lemma sift_292_12 : sift 292 primes12 = 191 := by decide +kernel
private lemma sift_10811_11 : sift 10811 primes11 = 5316 :=
  sift_join (q := 37) (by decide) sift_10811_12 sift_292_12
private lemma sift_348_11 : sift 348 primes11 = 209 := by decide +kernel
private lemma sift_10811_10 : sift 10811 primes10 = 5107 :=
  sift_join (q := 31) (by decide) sift_10811_11 sift_348_11
private lemma sift_372_10 : sift 372 primes10 = 207 := by decide +kernel
private lemma sift_10811_9 : sift 10811 primes9 = 4900 :=
  sift_join (q := 29) (by decide) sift_10811_10 sift_372_10
private lemma sift_470_9 : sift 470 primes9 = 228 := by decide +kernel
private lemma sift_10811_8 : sift 10811 primes8 = 4672 :=
  sift_join (q := 23) (by decide) sift_10811_9 sift_470_9
private lemma sift_569_8 : sift 569 primes8 = 234 := by decide +kernel
private lemma sift_10811_7 : sift 10811 primes7 = 4438 :=
  sift_join (q := 19) (by decide) sift_10811_8 sift_569_8
private lemma sift_183798_6 : sift 183798 primes6 = 88945 :=
  sift_join (q := 17) (by decide) sift_183798_7 sift_10811_7
private lemma sift_14138_16 : sift 14138 primes16 = 8189 := by decide +kernel
private lemma sift_266_16 : sift 266 primes16 = 201 := by decide +kernel
private lemma sift_14138_15 : sift 14138 primes15 = 7988 :=
  sift_join (q := 53) (by decide) sift_14138_16 sift_266_16
private lemma sift_300_15 : sift 300 primes15 = 215 := by decide +kernel
private lemma sift_14138_14 : sift 14138 primes14 = 7773 :=
  sift_join (q := 47) (by decide) sift_14138_15 sift_300_15
private lemma sift_328_14 : sift 328 primes14 = 223 := by decide +kernel
private lemma sift_14138_13 : sift 14138 primes13 = 7550 :=
  sift_join (q := 43) (by decide) sift_14138_14 sift_328_14
private lemma sift_344_13 : sift 344 primes13 = 224 := by decide +kernel
private lemma sift_14138_12 : sift 14138 primes12 = 7326 :=
  sift_join (q := 41) (by decide) sift_14138_13 sift_344_13
private lemma sift_382_12 : sift 382 primes12 = 234 := by decide +kernel
private lemma sift_14138_11 : sift 14138 primes11 = 7092 :=
  sift_join (q := 37) (by decide) sift_14138_12 sift_382_12
private lemma sift_456_11 : sift 456 primes11 = 253 := by decide +kernel
private lemma sift_14138_10 : sift 14138 primes10 = 6839 :=
  sift_join (q := 31) (by decide) sift_14138_11 sift_456_11
private lemma sift_487_10 : sift 487 primes10 = 250 := by decide +kernel
private lemma sift_14138_9 : sift 14138 primes9 = 6589 :=
  sift_join (q := 29) (by decide) sift_14138_10 sift_487_10
private lemma sift_614_9 : sift 614 primes9 = 274 := by decide +kernel
private lemma sift_14138_8 : sift 14138 primes8 = 6315 :=
  sift_join (q := 23) (by decide) sift_14138_9 sift_614_9
private lemma sift_744_8 : sift 744 primes8 = 300 := by decide +kernel
private lemma sift_14138_7 : sift 14138 primes7 = 6015 :=
  sift_join (q := 19) (by decide) sift_14138_8 sift_744_8
private lemma sift_831_7 : sift 831 primes7 = 292 := by decide +kernel
private lemma sift_14138_6 : sift 14138 primes6 = 5723 :=
  sift_join (q := 17) (by decide) sift_14138_7 sift_831_7
private lemma sift_183798_5 : sift 183798 primes5 = 83222 :=
  sift_join (q := 13) (by decide) sift_183798_6 sift_14138_6
private lemma sift_16708_17 : sift 16708 primes17 = 9952 := by decide +kernel
private lemma sift_283_17 : sift 283 primes17 = 213 := by decide +kernel
private lemma sift_16708_16 : sift 16708 primes16 = 9739 :=
  sift_join (q := 59) (by decide) sift_16708_17 sift_283_17
private lemma sift_315_16 : sift 315 primes16 = 227 := by decide +kernel
private lemma sift_16708_15 : sift 16708 primes15 = 9512 :=
  sift_join (q := 53) (by decide) sift_16708_16 sift_315_16
private lemma sift_355_15 : sift 355 primes15 = 244 := by decide +kernel
private lemma sift_16708_14 : sift 16708 primes14 = 9268 :=
  sift_join (q := 47) (by decide) sift_16708_15 sift_355_15
private lemma sift_388_14 : sift 388 primes14 = 254 := by decide +kernel
private lemma sift_16708_13 : sift 16708 primes13 = 9014 :=
  sift_join (q := 43) (by decide) sift_16708_14 sift_388_14
private lemma sift_407_13 : sift 407 primes13 = 255 := by decide +kernel
private lemma sift_16708_12 : sift 16708 primes12 = 8759 :=
  sift_join (q := 41) (by decide) sift_16708_13 sift_407_13
private lemma sift_451_12 : sift 451 primes12 = 263 := by decide +kernel
private lemma sift_16708_11 : sift 16708 primes11 = 8496 :=
  sift_join (q := 37) (by decide) sift_16708_12 sift_451_12
private lemma sift_538_11 : sift 538 primes11 = 284 := by decide +kernel
private lemma sift_16708_10 : sift 16708 primes10 = 8212 :=
  sift_join (q := 31) (by decide) sift_16708_11 sift_538_11
private lemma sift_576_10 : sift 576 primes10 = 281 := by decide +kernel
private lemma sift_16708_9 : sift 16708 primes9 = 7931 :=
  sift_join (q := 29) (by decide) sift_16708_10 sift_576_10
private lemma sift_726_9 : sift 726 primes9 = 321 := by decide +kernel
private lemma sift_16708_8 : sift 16708 primes8 = 7610 :=
  sift_join (q := 23) (by decide) sift_16708_9 sift_726_9
private lemma sift_879_8 : sift 879 primes8 = 347 := by decide +kernel
private lemma sift_16708_7 : sift 16708 primes7 = 7263 :=
  sift_join (q := 19) (by decide) sift_16708_8 sift_879_8
private lemma sift_982_7 : sift 982 primes7 = 340 := by decide +kernel
private lemma sift_16708_6 : sift 16708 primes6 = 6923 :=
  sift_join (q := 17) (by decide) sift_16708_7 sift_982_7
private lemma sift_1285_6 : sift 1285 primes6 = 380 := by decide +kernel
private lemma sift_16708_5 : sift 16708 primes5 = 6543 :=
  sift_join (q := 13) (by decide) sift_16708_6 sift_1285_6
private lemma sift_183798_4 : sift 183798 primes4 = 76679 :=
  sift_join (q := 11) (by decide) sift_183798_5 sift_16708_5
private lemma sift_26256_23 : sift 26256 primes23 = 17594 := by decide +kernel
private lemma sift_316_23 : sift 316 primes23 = 256 := by decide +kernel
private lemma sift_26256_22 : sift 26256 primes22 = 17338 :=
  sift_join (q := 83) (by decide) sift_26256_23 sift_316_23
private lemma sift_332_22 : sift 332 primes22 = 263 := by decide +kernel
private lemma sift_26256_21 : sift 26256 primes21 = 17075 :=
  sift_join (q := 79) (by decide) sift_26256_22 sift_332_22
private lemma sift_359_21 : sift 359 primes21 = 276 := by decide +kernel
private lemma sift_26256_20 : sift 26256 primes20 = 16799 :=
  sift_join (q := 73) (by decide) sift_26256_21 sift_359_21
private lemma sift_369_20 : sift 369 primes20 = 279 := by decide +kernel
private lemma sift_26256_19 : sift 26256 primes19 = 16520 :=
  sift_join (q := 71) (by decide) sift_26256_20 sift_369_20
private lemma sift_391_19 : sift 391 primes19 = 288 := by decide +kernel
private lemma sift_26256_18 : sift 26256 primes18 = 16232 :=
  sift_join (q := 67) (by decide) sift_26256_19 sift_391_19
private lemma sift_430_18 : sift 430 primes18 = 304 := by decide +kernel
private lemma sift_26256_17 : sift 26256 primes17 = 15928 :=
  sift_join (q := 61) (by decide) sift_26256_18 sift_430_18
private lemma sift_445_17 : sift 445 primes17 = 305 := by decide +kernel
private lemma sift_26256_16 : sift 26256 primes16 = 15623 :=
  sift_join (q := 59) (by decide) sift_26256_17 sift_445_17
private lemma sift_495_16 : sift 495 primes16 = 324 := by decide +kernel
private lemma sift_26256_15 : sift 26256 primes15 = 15299 :=
  sift_join (q := 53) (by decide) sift_26256_16 sift_495_16
private lemma sift_558_15 : sift 558 primes15 = 343 := by decide +kernel
private lemma sift_26256_14 : sift 26256 primes14 = 14956 :=
  sift_join (q := 47) (by decide) sift_26256_15 sift_558_15
private lemma sift_610_14 : sift 610 primes14 = 356 := by decide +kernel
private lemma sift_26256_13 : sift 26256 primes13 = 14600 :=
  sift_join (q := 43) (by decide) sift_26256_14 sift_610_14
private lemma sift_640_13 : sift 640 primes13 = 359 := by decide +kernel
private lemma sift_26256_12 : sift 26256 primes12 = 14241 :=
  sift_join (q := 41) (by decide) sift_26256_13 sift_640_13
private lemma sift_709_12 : sift 709 primes12 = 380 := by decide +kernel
private lemma sift_26256_11 : sift 26256 primes11 = 13861 :=
  sift_join (q := 37) (by decide) sift_26256_12 sift_709_12
private lemma sift_846_11 : sift 846 primes11 = 425 := by decide +kernel
private lemma sift_26256_10 : sift 26256 primes10 = 13436 :=
  sift_join (q := 31) (by decide) sift_26256_11 sift_846_11
private lemma sift_905_10 : sift 905 primes10 = 422 := by decide +kernel
private lemma sift_26256_9 : sift 26256 primes9 = 13014 :=
  sift_join (q := 29) (by decide) sift_26256_10 sift_905_10
private lemma sift_1141_9 : sift 1141 primes9 = 480 := by decide +kernel
private lemma sift_26256_8 : sift 26256 primes8 = 12534 :=
  sift_join (q := 23) (by decide) sift_26256_9 sift_1141_9
private lemma sift_1381_8 : sift 1381 primes8 = 527 := by decide +kernel
private lemma sift_26256_7 : sift 26256 primes7 = 12007 :=
  sift_join (q := 19) (by decide) sift_26256_8 sift_1381_8
private lemma sift_1544_7 : sift 1544 primes7 = 525 := by decide +kernel
private lemma sift_26256_6 : sift 26256 primes6 = 11482 :=
  sift_join (q := 17) (by decide) sift_26256_7 sift_1544_7
private lemma sift_2019_6 : sift 2019 primes6 = 615 := by decide +kernel
private lemma sift_26256_5 : sift 26256 primes5 = 10867 :=
  sift_join (q := 13) (by decide) sift_26256_6 sift_2019_6
private lemma sift_2386_5 : sift 2386 primes5 = 643 := by decide +kernel
private lemma sift_26256_4 : sift 26256 primes4 = 10224 :=
  sift_join (q := 11) (by decide) sift_26256_5 sift_2386_5
private lemma sift_183798_3 : sift 183798 primes3 = 66455 :=
  sift_join (q := 7) (by decide) sift_183798_4 sift_26256_4
private lemma sift_36759_28 : sift 36759 primes28 = 26354 := by decide +kernel
private lemma sift_343_28 : sift 343 primes28 = 290 := by decide +kernel
private lemma sift_36759_27 : sift 36759 primes27 = 26064 :=
  sift_join (q := 107) (by decide) sift_36759_28 sift_343_28
private lemma sift_356_27 : sift 356 primes27 = 296 := by decide +kernel
private lemma sift_36759_26 : sift 36759 primes26 = 25768 :=
  sift_join (q := 103) (by decide) sift_36759_27 sift_356_27
private lemma sift_363_26 : sift 363 primes26 = 297 := by decide +kernel
private lemma sift_36759_25 : sift 36759 primes25 = 25471 :=
  sift_join (q := 101) (by decide) sift_36759_26 sift_363_26
private lemma sift_378_25 : sift 378 primes25 = 307 := by decide +kernel
private lemma sift_36759_24 : sift 36759 primes24 = 25164 :=
  sift_join (q := 97) (by decide) sift_36759_25 sift_378_25
private lemma sift_413_24 : sift 413 primes24 = 323 := by decide +kernel
private lemma sift_36759_23 : sift 36759 primes23 = 24841 :=
  sift_join (q := 89) (by decide) sift_36759_24 sift_413_24
private lemma sift_442_23 : sift 442 primes23 = 339 := by decide +kernel
private lemma sift_36759_22 : sift 36759 primes22 = 24502 :=
  sift_join (q := 83) (by decide) sift_36759_23 sift_442_23
private lemma sift_465_22 : sift 465 primes22 = 345 := by decide +kernel
private lemma sift_36759_21 : sift 36759 primes21 = 24157 :=
  sift_join (q := 79) (by decide) sift_36759_22 sift_465_22
private lemma sift_503_21 : sift 503 primes21 = 362 := by decide +kernel
private lemma sift_36759_20 : sift 36759 primes20 = 23795 :=
  sift_join (q := 73) (by decide) sift_36759_21 sift_503_21
private lemma sift_517_20 : sift 517 primes20 = 364 := by decide +kernel
private lemma sift_36759_19 : sift 36759 primes19 = 23431 :=
  sift_join (q := 71) (by decide) sift_36759_20 sift_517_20
private lemma sift_548_19 : sift 548 primes19 = 373 := by decide +kernel
private lemma sift_36759_18 : sift 36759 primes18 = 23058 :=
  sift_join (q := 67) (by decide) sift_36759_19 sift_548_19
private lemma sift_602_18 : sift 602 primes18 = 394 := by decide +kernel
private lemma sift_36759_17 : sift 36759 primes17 = 22664 :=
  sift_join (q := 61) (by decide) sift_36759_18 sift_602_18
private lemma sift_623_17 : sift 623 primes17 = 398 := by decide +kernel
private lemma sift_36759_16 : sift 36759 primes16 = 22266 :=
  sift_join (q := 59) (by decide) sift_36759_17 sift_623_17
private lemma sift_693_16 : sift 693 primes16 = 432 := by decide +kernel
private lemma sift_36759_15 : sift 36759 primes15 = 21834 :=
  sift_join (q := 53) (by decide) sift_36759_16 sift_693_16
private lemma sift_782_15 : sift 782 primes15 = 470 := by decide +kernel
private lemma sift_36759_14 : sift 36759 primes14 = 21364 :=
  sift_join (q := 47) (by decide) sift_36759_15 sift_782_15
private lemma sift_854_14 : sift 854 primes14 = 490 := by decide +kernel
private lemma sift_36759_13 : sift 36759 primes13 = 20874 :=
  sift_join (q := 43) (by decide) sift_36759_14 sift_854_14
private lemma sift_896_13 : sift 896 primes13 = 493 := by decide +kernel
private lemma sift_36759_12 : sift 36759 primes12 = 20381 :=
  sift_join (q := 41) (by decide) sift_36759_13 sift_896_13
private lemma sift_993_12 : sift 993 primes12 = 516 := by decide +kernel
private lemma sift_36759_11 : sift 36759 primes11 = 19865 :=
  sift_join (q := 37) (by decide) sift_36759_12 sift_993_12
private lemma sift_1185_11 : sift 1185 primes11 = 569 := by decide +kernel
private lemma sift_36759_10 : sift 36759 primes10 = 19296 :=
  sift_join (q := 31) (by decide) sift_36759_11 sift_1185_11
private lemma sift_1267_10 : sift 1267 primes10 = 567 := by decide +kernel
private lemma sift_36759_9 : sift 36759 primes9 = 18729 :=
  sift_join (q := 29) (by decide) sift_36759_10 sift_1267_10
private lemma sift_1598_9 : sift 1598 primes9 = 662 := by decide +kernel
private lemma sift_36759_8 : sift 36759 primes8 = 18067 :=
  sift_join (q := 23) (by decide) sift_36759_9 sift_1598_9
private lemma sift_1934_8 : sift 1934 primes8 = 730 := by decide +kernel
private lemma sift_36759_7 : sift 36759 primes7 = 17337 :=
  sift_join (q := 19) (by decide) sift_36759_8 sift_1934_8
private lemma sift_2162_7 : sift 2162 primes7 = 743 := by decide +kernel
private lemma sift_36759_6 : sift 36759 primes6 = 16594 :=
  sift_join (q := 17) (by decide) sift_36759_7 sift_2162_7
private lemma sift_2827_6 : sift 2827 primes6 = 890 := by decide +kernel
private lemma sift_36759_5 : sift 36759 primes5 = 15704 :=
  sift_join (q := 13) (by decide) sift_36759_6 sift_2827_6
private lemma sift_3341_5 : sift 3341 primes5 = 966 := by decide +kernel
private lemma sift_36759_4 : sift 36759 primes4 = 14738 :=
  sift_join (q := 11) (by decide) sift_36759_5 sift_3341_5
private lemma sift_5251_7 : sift 5251 primes7 = 1953 := by decide +kernel
private lemma sift_308_7 : sift 308 primes7 = 143 := by decide +kernel
private lemma sift_5251_6 : sift 5251 primes6 = 1810 :=
  sift_join (q := 17) (by decide) sift_5251_7 sift_308_7
private lemma sift_403_6 : sift 403 primes6 = 148 := by decide +kernel
private lemma sift_5251_5 : sift 5251 primes5 = 1662 :=
  sift_join (q := 13) (by decide) sift_5251_6 sift_403_6
private lemma sift_477_5 : sift 477 primes5 = 130 := by decide +kernel
private lemma sift_5251_4 : sift 5251 primes4 = 1532 :=
  sift_join (q := 11) (by decide) sift_5251_5 sift_477_5
private lemma sift_36759_3 : sift 36759 primes3 = 13206 :=
  sift_join (q := 7) (by decide) sift_36759_4 sift_5251_4
private lemma sift_183798_2 : sift 183798 primes2 = 53249 :=
  sift_join (q := 5) (by decide) sift_183798_3 sift_36759_3
private lemma sift_61266_38 : sift 61266 primes38 = 48188 := by decide +kernel
private lemma sift_375_38 : sift 375 primes38 = 335 := by decide +kernel
private lemma sift_61266_37 : sift 61266 primes37 = 47853 :=
  sift_join (q := 163) (by decide) sift_61266_38 sift_375_38
private lemma sift_390_37 : sift 390 primes37 = 343 := by decide +kernel
private lemma sift_61266_36 : sift 61266 primes36 = 47510 :=
  sift_join (q := 157) (by decide) sift_61266_37 sift_390_37
private lemma sift_405_36 : sift 405 primes36 = 352 := by decide +kernel
private lemma sift_61266_35 : sift 61266 primes35 = 47158 :=
  sift_join (q := 151) (by decide) sift_61266_36 sift_405_36
private lemma sift_411_35 : sift 411 primes35 = 355 := by decide +kernel
private lemma sift_61266_34 : sift 61266 primes34 = 46803 :=
  sift_join (q := 149) (by decide) sift_61266_35 sift_411_35
private lemma sift_440_34 : sift 440 primes34 = 376 := by decide +kernel
private lemma sift_61266_33 : sift 61266 primes33 = 46427 :=
  sift_join (q := 139) (by decide) sift_61266_34 sift_440_34
private lemma sift_447_33 : sift 447 primes33 = 377 := by decide +kernel
private lemma sift_61266_32 : sift 61266 primes32 = 46050 :=
  sift_join (q := 137) (by decide) sift_61266_33 sift_447_33
private lemma sift_467_32 : sift 467 primes32 = 385 := by decide +kernel
private lemma sift_61266_31 : sift 61266 primes31 = 45665 :=
  sift_join (q := 131) (by decide) sift_61266_32 sift_467_32
private lemma sift_482_31 : sift 482 primes31 = 393 := by decide +kernel
private lemma sift_61266_30 : sift 61266 primes30 = 45272 :=
  sift_join (q := 127) (by decide) sift_61266_31 sift_482_31
private lemma sift_542_30 : sift 542 primes30 = 431 := by decide +kernel
private lemma sift_61266_29 : sift 61266 primes29 = 44841 :=
  sift_join (q := 113) (by decide) sift_61266_30 sift_542_30
private lemma sift_562_29 : sift 562 primes29 = 440 := by decide +kernel
private lemma sift_61266_28 : sift 61266 primes28 = 44401 :=
  sift_join (q := 109) (by decide) sift_61266_29 sift_562_29
private lemma sift_572_28 : sift 572 primes28 = 440 := by decide +kernel
private lemma sift_61266_27 : sift 61266 primes27 = 43961 :=
  sift_join (q := 107) (by decide) sift_61266_28 sift_572_28
private lemma sift_594_27 : sift 594 primes27 = 450 := by decide +kernel
private lemma sift_61266_26 : sift 61266 primes26 = 43511 :=
  sift_join (q := 103) (by decide) sift_61266_27 sift_594_27
private lemma sift_606_26 : sift 606 primes26 = 452 := by decide +kernel
private lemma sift_61266_25 : sift 61266 primes25 = 43059 :=
  sift_join (q := 101) (by decide) sift_61266_26 sift_606_26
private lemma sift_631_25 : sift 631 primes25 = 466 := by decide +kernel
private lemma sift_61266_24 : sift 61266 primes24 = 42593 :=
  sift_join (q := 97) (by decide) sift_61266_25 sift_631_25
private lemma sift_688_24 : sift 688 primes24 = 501 := by decide +kernel
private lemma sift_61266_23 : sift 61266 primes23 = 42092 :=
  sift_join (q := 89) (by decide) sift_61266_24 sift_688_24
private lemma sift_738_23 : sift 738 primes23 = 529 := by decide +kernel
private lemma sift_61266_22 : sift 61266 primes22 = 41563 :=
  sift_join (q := 83) (by decide) sift_61266_23 sift_738_23
private lemma sift_775_22 : sift 775 primes22 = 545 := by decide +kernel
private lemma sift_61266_21 : sift 61266 primes21 = 41018 :=
  sift_join (q := 79) (by decide) sift_61266_22 sift_775_22
private lemma sift_839_21 : sift 839 primes21 = 576 := by decide +kernel
private lemma sift_61266_20 : sift 61266 primes20 = 40442 :=
  sift_join (q := 73) (by decide) sift_61266_21 sift_839_21
private lemma sift_862_20 : sift 862 primes20 = 582 := by decide +kernel
private lemma sift_61266_19 : sift 61266 primes19 = 39860 :=
  sift_join (q := 71) (by decide) sift_61266_20 sift_862_20
private lemma sift_914_19 : sift 914 primes19 = 600 := by decide +kernel
private lemma sift_61266_18 : sift 61266 primes18 = 39260 :=
  sift_join (q := 67) (by decide) sift_61266_19 sift_914_19
private lemma sift_1004_18 : sift 1004 primes18 = 639 := by decide +kernel
private lemma sift_61266_17 : sift 61266 primes17 = 38621 :=
  sift_join (q := 61) (by decide) sift_61266_18 sift_1004_18
private lemma sift_1038_17 : sift 1038 primes17 = 644 := by decide +kernel
private lemma sift_61266_16 : sift 61266 primes16 = 37977 :=
  sift_join (q := 59) (by decide) sift_61266_17 sift_1038_17
private lemma sift_1155_16 : sift 1155 primes16 = 689 := by decide +kernel
private lemma sift_61266_15 : sift 61266 primes15 = 37288 :=
  sift_join (q := 53) (by decide) sift_61266_16 sift_1155_16
private lemma sift_1303_15 : sift 1303 primes15 = 750 := by decide +kernel
private lemma sift_61266_14 : sift 61266 primes14 = 36538 :=
  sift_join (q := 47) (by decide) sift_61266_15 sift_1303_15
private lemma sift_1424_14 : sift 1424 primes14 = 779 := by decide +kernel
private lemma sift_61266_13 : sift 61266 primes13 = 35759 :=
  sift_join (q := 43) (by decide) sift_61266_14 sift_1424_14
private lemma sift_1494_13 : sift 1494 primes13 = 788 := by decide +kernel
private lemma sift_61266_12 : sift 61266 primes12 = 34971 :=
  sift_join (q := 41) (by decide) sift_61266_13 sift_1494_13
private lemma sift_1655_12 : sift 1655 primes12 = 825 := by decide +kernel
private lemma sift_61266_11 : sift 61266 primes11 = 34146 :=
  sift_join (q := 37) (by decide) sift_61266_12 sift_1655_12
private lemma sift_1976_11 : sift 1976 primes11 = 925 := by decide +kernel
private lemma sift_61266_10 : sift 61266 primes10 = 33221 :=
  sift_join (q := 31) (by decide) sift_61266_11 sift_1976_11
private lemma sift_2112_10 : sift 2112 primes10 = 933 := by decide +kernel
private lemma sift_61266_9 : sift 61266 primes9 = 32288 :=
  sift_join (q := 29) (by decide) sift_61266_10 sift_2112_10
private lemma sift_2663_9 : sift 2663 primes9 = 1105 := by decide +kernel
private lemma sift_61266_8 : sift 61266 primes8 = 31183 :=
  sift_join (q := 23) (by decide) sift_61266_9 sift_2663_9
private lemma sift_3224_8 : sift 3224 primes8 = 1242 := by decide +kernel
private lemma sift_61266_7 : sift 61266 primes7 = 29941 :=
  sift_join (q := 19) (by decide) sift_61266_8 sift_3224_8
private lemma sift_3603_7 : sift 3603 primes7 = 1285 := by decide +kernel
private lemma sift_61266_6 : sift 61266 primes6 = 28656 :=
  sift_join (q := 17) (by decide) sift_61266_7 sift_3603_7
private lemma sift_4712_7 : sift 4712 primes7 = 1728 := by decide +kernel
private lemma sift_277_7 : sift 277 primes7 = 134 := by decide +kernel
private lemma sift_4712_6 : sift 4712 primes6 = 1594 :=
  sift_join (q := 17) (by decide) sift_4712_7 sift_277_7
private lemma sift_61266_5 : sift 61266 primes5 = 27062 :=
  sift_join (q := 13) (by decide) sift_61266_6 sift_4712_6
private lemma sift_5569_8 : sift 5569 primes8 = 2236 := by decide +kernel
private lemma sift_293_8 : sift 293 primes8 = 153 := by decide +kernel
private lemma sift_5569_7 : sift 5569 primes7 = 2083 :=
  sift_join (q := 19) (by decide) sift_5569_8 sift_293_8
private lemma sift_327_7 : sift 327 primes7 = 148 := by decide +kernel
private lemma sift_5569_6 : sift 5569 primes6 = 1935 :=
  sift_join (q := 17) (by decide) sift_5569_7 sift_327_7
private lemma sift_428_6 : sift 428 primes6 = 151 := by decide +kernel
private lemma sift_5569_5 : sift 5569 primes5 = 1784 :=
  sift_join (q := 13) (by decide) sift_5569_6 sift_428_6
private lemma sift_61266_4 : sift 61266 primes4 = 25278 :=
  sift_join (q := 11) (by decide) sift_61266_5 sift_5569_5
private lemma sift_8752_11 : sift 8752 primes11 = 4254 := by decide +kernel
private lemma sift_282_11 : sift 282 primes11 = 179 := by decide +kernel
private lemma sift_8752_10 : sift 8752 primes10 = 4075 :=
  sift_join (q := 31) (by decide) sift_8752_11 sift_282_11
private lemma sift_301_10 : sift 301 primes10 = 179 := by decide +kernel
private lemma sift_8752_9 : sift 8752 primes9 = 3896 :=
  sift_join (q := 29) (by decide) sift_8752_10 sift_301_10
private lemma sift_380_9 : sift 380 primes9 = 199 := by decide +kernel
private lemma sift_8752_8 : sift 8752 primes8 = 3697 :=
  sift_join (q := 23) (by decide) sift_8752_9 sift_380_9
private lemma sift_460_8 : sift 460 primes8 = 206 := by decide +kernel
private lemma sift_8752_7 : sift 8752 primes7 = 3491 :=
  sift_join (q := 19) (by decide) sift_8752_8 sift_460_8
private lemma sift_514_7 : sift 514 primes7 = 196 := by decide +kernel
private lemma sift_8752_6 : sift 8752 primes6 = 3295 :=
  sift_join (q := 17) (by decide) sift_8752_7 sift_514_7
private lemma sift_673_6 : sift 673 primes6 = 207 := by decide +kernel
private lemma sift_8752_5 : sift 8752 primes5 = 3088 :=
  sift_join (q := 13) (by decide) sift_8752_6 sift_673_6
private lemma sift_795_5 : sift 795 primes5 = 200 := by decide +kernel
private lemma sift_8752_4 : sift 8752 primes4 = 2888 :=
  sift_join (q := 11) (by decide) sift_8752_5 sift_795_5
private lemma sift_61266_3 : sift 61266 primes3 = 22390 :=
  sift_join (q := 7) (by decide) sift_61266_4 sift_8752_4
private lemma sift_12253_14 : sift 12253 primes14 = 6693 := by decide +kernel
private lemma sift_284_14 : sift 284 primes14 = 198 := by decide +kernel
private lemma sift_12253_13 : sift 12253 primes13 = 6495 :=
  sift_join (q := 43) (by decide) sift_12253_14 sift_284_14
private lemma sift_298_13 : sift 298 primes13 = 201 := by decide +kernel
private lemma sift_12253_12 : sift 12253 primes12 = 6294 :=
  sift_join (q := 41) (by decide) sift_12253_13 sift_298_13
private lemma sift_331_12 : sift 331 primes12 = 209 := by decide +kernel
private lemma sift_12253_11 : sift 12253 primes11 = 6085 :=
  sift_join (q := 37) (by decide) sift_12253_12 sift_331_12
private lemma sift_395_11 : sift 395 primes11 = 229 := by decide +kernel
private lemma sift_12253_10 : sift 12253 primes10 = 5856 :=
  sift_join (q := 31) (by decide) sift_12253_11 sift_395_11
private lemma sift_422_10 : sift 422 primes10 = 227 := by decide +kernel
private lemma sift_12253_9 : sift 12253 primes9 = 5629 :=
  sift_join (q := 29) (by decide) sift_12253_10 sift_422_10
private lemma sift_532_9 : sift 532 primes9 = 249 := by decide +kernel
private lemma sift_12253_8 : sift 12253 primes8 = 5380 :=
  sift_join (q := 23) (by decide) sift_12253_9 sift_532_9
private lemma sift_644_8 : sift 644 primes8 = 260 := by decide +kernel
private lemma sift_12253_7 : sift 12253 primes7 = 5120 :=
  sift_join (q := 19) (by decide) sift_12253_8 sift_644_8
private lemma sift_720_7 : sift 720 primes7 = 257 := by decide +kernel
private lemma sift_12253_6 : sift 12253 primes6 = 4863 :=
  sift_join (q := 17) (by decide) sift_12253_7 sift_720_7
private lemma sift_942_6 : sift 942 primes6 = 284 := by decide +kernel
private lemma sift_12253_5 : sift 12253 primes5 = 4579 :=
  sift_join (q := 13) (by decide) sift_12253_6 sift_942_6
private lemma sift_1113_5 : sift 1113 primes5 = 277 := by decide +kernel
private lemma sift_12253_4 : sift 12253 primes4 = 4302 :=
  sift_join (q := 11) (by decide) sift_12253_5 sift_1113_5
private lemma sift_1750_4 : sift 1750 primes4 = 380 := by decide +kernel
private lemma sift_12253_3 : sift 12253 primes3 = 3922 :=
  sift_join (q := 7) (by decide) sift_12253_4 sift_1750_4
private lemma sift_61266_2 : sift 61266 primes2 = 18468 :=
  sift_join (q := 5) (by decide) sift_61266_3 sift_12253_3
private lemma sift_183798_1 : sift 183798 primes1 = 34781 :=
  sift_join (q := 3) (by decide) sift_183798_2 sift_61266_2
private lemma sift_367596_0 : sift 367596 primes0 = 31240 :=
  sift_join (q := 2) (by decide) sift_367596_1 sift_183798_1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private lemma smallPrimes_computed : smallPrimes 367596 = primes0 := by decide +kernel

private lemma computedPrimeIndex : Nat.count Nat.Prime 367597 = 31349 := by
  rw [show 367597 = 367596 + 1 by decide, count_primes_via_sift (by decide), smallPrimes_computed,
    sift_367596_0]
  rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert0 :
    facRun 1 256 1 = 356011 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert1 :
    facRun 257 256 356011 = 17221 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert2 :
    facRun 513 256 17221 = 316165 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert3 :
    facRun 769 256 316165 = 206656 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert4 :
    facRun 1025 256 206656 = 163651 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert5 :
    facRun 1281 256 163651 = 225711 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert6 :
    facRun 1537 256 225711 = 1916 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert7 :
    facRun 1793 256 1916 = 97575 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert8 :
    facRun 2049 256 97575 = 228980 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert9 :
    facRun 2305 256 228980 = 162158 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert10 :
    facRun 2561 256 162158 = 103837 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert11 :
    facRun 2817 256 103837 = 89875 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert12 :
    facRun 3073 256 89875 = 256371 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert13 :
    facRun 3329 256 256371 = 70199 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert14 :
    facRun 3585 256 70199 = 74868 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert15 :
    facRun 3841 256 74868 = 88167 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert16 :
    facRun 4097 256 88167 = 32641 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert17 :
    facRun 4353 256 32641 = 129695 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert18 :
    facRun 4609 256 129695 = 49231 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert19 :
    facRun 4865 256 49231 = 20155 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert20 :
    facRun 5121 256 20155 = 350866 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert21 :
    facRun 5377 256 350866 = 212251 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert22 :
    facRun 5633 256 212251 = 7112 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert23 :
    facRun 5889 256 7112 = 252365 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert24 :
    facRun 6145 256 252365 = 310188 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert25 :
    facRun 6401 256 310188 = 232996 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert26 :
    facRun 6657 256 232996 = 181368 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert27 :
    facRun 6913 256 181368 = 223310 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert28 :
    facRun 7169 256 223310 = 37235 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert29 :
    facRun 7425 256 37235 = 51343 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert30 :
    facRun 7681 256 51343 = 101716 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert31 :
    facRun 7937 256 101716 = 107986 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert32 :
    facRun 8193 256 107986 = 290147 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert33 :
    facRun 8449 256 290147 = 142797 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert34 :
    facRun 8705 256 142797 = 339661 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert35 :
    facRun 8961 256 339661 = 163877 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert36 :
    facRun 9217 256 163877 = 243056 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert37 :
    facRun 9473 256 243056 = 88610 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert38 :
    facRun 9729 256 88610 = 39675 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert39 :
    facRun 9985 256 39675 = 2662 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert40 :
    facRun 10241 256 2662 = 310566 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert41 :
    facRun 10497 256 310566 = 137134 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert42 :
    facRun 10753 256 137134 = 259266 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert43 :
    facRun 11009 256 259266 = 316724 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert44 :
    facRun 11265 256 316724 = 319333 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert45 :
    facRun 11521 256 319333 = 3979 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert46 :
    facRun 11777 256 3979 = 88242 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert47 :
    facRun 12033 256 88242 = 335101 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert48 :
    facRun 12289 256 335101 = 104872 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert49 :
    facRun 12545 256 104872 = 190492 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert50 :
    facRun 12801 256 190492 = 246555 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert51 :
    facRun 13057 256 246555 = 28316 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert52 :
    facRun 13313 256 28316 = 184458 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert53 :
    facRun 13569 256 184458 = 945 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert54 :
    facRun 13825 256 945 = 130078 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert55 :
    facRun 14081 256 130078 = 249413 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert56 :
    facRun 14337 256 249413 = 121442 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert57 :
    facRun 14593 256 121442 = 172769 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert58 :
    facRun 14849 256 172769 = 2602 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert59 :
    facRun 15105 256 2602 = 248103 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert60 :
    facRun 15361 256 248103 = 173499 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert61 :
    facRun 15617 256 173499 = 317446 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert62 :
    facRun 15873 256 317446 = 137703 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert63 :
    facRun 16129 256 137703 = 347764 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert64 :
    facRun 16385 256 347764 = 309622 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert65 :
    facRun 16641 256 309622 = 228216 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert66 :
    facRun 16897 256 228216 = 354197 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert67 :
    facRun 17153 256 354197 = 77912 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert68 :
    facRun 17409 256 77912 = 313140 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert69 :
    facRun 17665 256 313140 = 147474 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert70 :
    facRun 17921 256 147474 = 78931 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert71 :
    facRun 18177 256 78931 = 252414 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert72 :
    facRun 18433 256 252414 = 11344 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert73 :
    facRun 18689 256 11344 = 334525 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert74 :
    facRun 18945 256 334525 = 330990 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert75 :
    facRun 19201 256 330990 = 145308 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert76 :
    facRun 19457 256 145308 = 32783 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert77 :
    facRun 19713 256 32783 = 324447 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert78 :
    facRun 19969 256 324447 = 247544 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert79 :
    facRun 20225 256 247544 = 158357 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert80 :
    facRun 20481 256 158357 = 144931 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert81 :
    facRun 20737 256 144931 = 80248 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert82 :
    facRun 20993 256 80248 = 314646 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert83 :
    facRun 21249 256 314646 = 107639 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert84 :
    facRun 21505 256 107639 = 297776 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert85 :
    facRun 21761 256 297776 = 244642 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert86 :
    facRun 22017 256 244642 = 175408 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert87 :
    facRun 22273 256 175408 = 61697 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert88 :
    facRun 22529 256 61697 = 339386 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert89 :
    facRun 22785 256 339386 = 48844 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert90 :
    facRun 23041 256 48844 = 117474 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert91 :
    facRun 23297 256 117474 = 278662 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert92 :
    facRun 23553 256 278662 = 92316 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert93 :
    facRun 23809 256 92316 = 116565 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert94 :
    facRun 24065 256 116565 = 350946 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert95 :
    facRun 24321 256 350946 = 338749 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert96 :
    facRun 24577 256 338749 = 175351 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert97 :
    facRun 24833 256 175351 = 359841 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert98 :
    facRun 25089 256 359841 = 318638 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert99 :
    facRun 25345 256 318638 = 144799 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert100 :
    facRun 25601 256 144799 = 299893 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert101 :
    facRun 25857 256 299893 = 125815 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert102 :
    facRun 26113 256 125815 = 98497 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert103 :
    facRun 26369 256 98497 = 57680 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert104 :
    facRun 26625 256 57680 = 176719 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert105 :
    facRun 26881 256 176719 = 138541 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert106 :
    facRun 27137 256 138541 = 28027 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert107 :
    facRun 27393 256 28027 = 39698 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert108 :
    facRun 27649 256 39698 = 26212 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert109 :
    facRun 27905 256 26212 = 173759 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert110 :
    facRun 28161 256 173759 = 313339 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert111 :
    facRun 28417 256 313339 = 280890 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert112 :
    facRun 28673 256 280890 = 34587 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert113 :
    facRun 28929 256 34587 = 160206 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert114 :
    facRun 29185 256 160206 = 65418 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert115 :
    facRun 29441 256 65418 = 138662 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert116 :
    facRun 29697 256 138662 = 313926 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert117 :
    facRun 29953 256 313926 = 117998 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert118 :
    facRun 30209 256 117998 = 268409 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert119 :
    facRun 30465 256 268409 = 333204 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert120 :
    facRun 30721 256 333204 = 30884 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert121 :
    facRun 30977 256 30884 = 45508 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert122 :
    facRun 31233 256 45508 = 100369 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert123 :
    facRun 31489 256 100369 = 6557 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert124 :
    facRun 31745 256 6557 = 244049 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert125 :
    facRun 32001 256 244049 = 97691 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert126 :
    facRun 32257 256 97691 = 349715 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert127 :
    facRun 32513 256 349715 = 297077 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert128 :
    facRun 32769 256 297077 = 33397 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert129 :
    facRun 33025 256 33397 = 205775 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert130 :
    facRun 33281 256 205775 = 341895 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert131 :
    facRun 33537 256 341895 = 352979 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert132 :
    facRun 33793 256 352979 = 319167 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert133 :
    facRun 34049 256 319167 = 364471 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert134 :
    facRun 34305 256 364471 = 60313 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert135 :
    facRun 34561 256 60313 = 325136 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert136 :
    facRun 34817 256 325136 = 326122 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert137 :
    facRun 35073 256 326122 = 353975 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert138 :
    facRun 35329 256 353975 = 172355 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert139 :
    facRun 35585 256 172355 = 239979 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert140 :
    facRun 35841 256 239979 = 31738 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert141 :
    facRun 36097 256 31738 = 287192 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert142 :
    facRun 36353 256 287192 = 262978 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert143 :
    facRun 36609 256 262978 = 248622 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert144 :
    facRun 36865 256 248622 = 194990 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert145 :
    facRun 37121 256 194990 = 131983 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert146 :
    facRun 37377 256 131983 = 289800 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert147 :
    facRun 37633 256 289800 = 210047 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert148 :
    facRun 37889 256 210047 = 61841 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert149 :
    facRun 38145 256 61841 = 335835 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert150 :
    facRun 38401 256 335835 = 176921 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert151 :
    facRun 38657 256 176921 = 331394 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert152 :
    facRun 38913 256 331394 = 64067 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert153 :
    facRun 39169 256 64067 = 87742 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert154 :
    facRun 39425 256 87742 = 159561 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert155 :
    facRun 39681 256 159561 = 45100 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert156 :
    facRun 39937 256 45100 = 156610 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert157 :
    facRun 40193 256 156610 = 65995 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert158 :
    facRun 40449 256 65995 = 296476 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert159 :
    facRun 40705 256 296476 = 209838 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert160 :
    facRun 40961 256 209838 = 355812 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert161 :
    facRun 41217 256 355812 = 69995 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert162 :
    facRun 41473 256 69995 = 366605 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert163 :
    facRun 41729 256 366605 = 222929 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert164 :
    facRun 41985 256 222929 = 196181 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert165 :
    facRun 42241 256 196181 = 93840 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert166 :
    facRun 42497 256 93840 = 241498 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert167 :
    facRun 42753 256 241498 = 214577 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert168 :
    facRun 43009 256 214577 = 226977 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert169 :
    facRun 43265 256 226977 = 15741 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert170 :
    facRun 43521 256 15741 = 291695 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert171 :
    facRun 43777 256 291695 = 322462 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert172 :
    facRun 44033 256 322462 = 242990 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert173 :
    facRun 44289 256 242990 = 56032 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert174 :
    facRun 44545 256 56032 = 183952 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert175 :
    facRun 44801 256 183952 = 320433 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert176 :
    facRun 45057 256 320433 = 306766 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert177 :
    facRun 45313 256 306766 = 188247 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert178 :
    facRun 45569 256 188247 = 134907 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert179 :
    facRun 45825 256 134907 = 2055 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert180 :
    facRun 46081 256 2055 = 217293 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert181 :
    facRun 46337 256 217293 = 270497 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert182 :
    facRun 46593 256 270497 = 28151 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert183 :
    facRun 46849 256 28151 = 46499 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert184 :
    facRun 47105 256 46499 = 37019 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert185 :
    facRun 47361 256 37019 = 16113 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert186 :
    facRun 47617 256 16113 = 341127 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert187 :
    facRun 47873 256 341127 = 146221 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert188 :
    facRun 48129 256 146221 = 209526 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert189 :
    facRun 48385 256 209526 = 362006 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert190 :
    facRun 48641 256 362006 = 72755 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert191 :
    facRun 48897 256 72755 = 302425 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert192 :
    facRun 49153 256 302425 = 115010 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert193 :
    facRun 49409 256 115010 = 172256 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert194 :
    facRun 49665 256 172256 = 359822 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert195 :
    facRun 49921 256 359822 = 35929 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert196 :
    facRun 50177 256 35929 = 200398 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert197 :
    facRun 50433 256 200398 = 22196 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert198 :
    facRun 50689 256 22196 = 343784 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert199 :
    facRun 50945 256 343784 = 263283 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert200 :
    facRun 51201 256 263283 = 153507 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert201 :
    facRun 51457 256 153507 = 102462 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert202 :
    facRun 51713 256 102462 = 281914 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert203 :
    facRun 51969 256 281914 = 160020 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert204 :
    facRun 52225 256 160020 = 10897 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert205 :
    facRun 52481 256 10897 = 1049 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert206 :
    facRun 52737 256 1049 = 14300 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert207 :
    facRun 52993 256 14300 = 5156 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert208 :
    facRun 53249 256 5156 = 327213 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert209 :
    facRun 53505 256 327213 = 291269 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert210 :
    facRun 53761 256 291269 = 75987 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert211 :
    facRun 54017 256 75987 = 180636 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert212 :
    facRun 54273 256 180636 = 243819 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert213 :
    facRun 54529 256 243819 = 196667 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert214 :
    facRun 54785 256 196667 = 220543 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert215 :
    facRun 55041 256 220543 = 337197 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert216 :
    facRun 55297 256 337197 = 295552 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert217 :
    facRun 55553 256 295552 = 209397 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert218 :
    facRun 55809 256 209397 = 177441 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert219 :
    facRun 56065 256 177441 = 188832 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert220 :
    facRun 56321 256 188832 = 327581 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert221 :
    facRun 56577 256 327581 = 4387 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert222 :
    facRun 56833 256 4387 = 45212 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert223 :
    facRun 57089 256 45212 = 84455 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert224 :
    facRun 57345 256 84455 = 340636 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert225 :
    facRun 57601 256 340636 = 300889 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert226 :
    facRun 57857 256 300889 = 131468 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert227 :
    facRun 58113 256 131468 = 358127 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert228 :
    facRun 58369 256 358127 = 41563 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert229 :
    facRun 58625 256 41563 = 227921 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert230 :
    facRun 58881 256 227921 = 300695 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert231 :
    facRun 59137 256 300695 = 11553 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert232 :
    facRun 59393 256 11553 = 234294 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert233 :
    facRun 59649 256 234294 = 263753 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert234 :
    facRun 59905 256 263753 = 273769 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert235 :
    facRun 60161 256 273769 = 22185 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert236 :
    facRun 60417 256 22185 = 267584 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert237 :
    facRun 60673 256 267584 = 352912 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert238 :
    facRun 60929 256 352912 = 348948 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert239 :
    facRun 61185 256 348948 = 243849 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert240 :
    facRun 61441 256 243849 = 164178 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert241 :
    facRun 61697 256 164178 = 233688 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert242 :
    facRun 61953 256 233688 = 210305 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert243 :
    facRun 62209 256 210305 = 124441 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma facCert244 :
    facRun 62465 236 124441 = 51661 := by decide +kernel

private lemma facJoin1_512 : facRun 1 512 1 = 17221 :=
  facRun_join rfl rfl facCert0 facCert1

private lemma facJoin513_512 : facRun 513 512 17221 = 206656 :=
  facRun_join rfl rfl facCert2 facCert3

private lemma facJoin1025_512 : facRun 1025 512 206656 = 225711 :=
  facRun_join rfl rfl facCert4 facCert5

private lemma facJoin1537_512 : facRun 1537 512 225711 = 97575 :=
  facRun_join rfl rfl facCert6 facCert7

private lemma facJoin2049_512 : facRun 2049 512 97575 = 162158 :=
  facRun_join rfl rfl facCert8 facCert9

private lemma facJoin2561_512 : facRun 2561 512 162158 = 89875 :=
  facRun_join rfl rfl facCert10 facCert11

private lemma facJoin3073_512 : facRun 3073 512 89875 = 70199 :=
  facRun_join rfl rfl facCert12 facCert13

private lemma facJoin3585_512 : facRun 3585 512 70199 = 88167 :=
  facRun_join rfl rfl facCert14 facCert15

private lemma facJoin4097_512 : facRun 4097 512 88167 = 129695 :=
  facRun_join rfl rfl facCert16 facCert17

private lemma facJoin4609_512 : facRun 4609 512 129695 = 20155 :=
  facRun_join rfl rfl facCert18 facCert19

private lemma facJoin5121_512 : facRun 5121 512 20155 = 212251 :=
  facRun_join rfl rfl facCert20 facCert21

private lemma facJoin5633_512 : facRun 5633 512 212251 = 252365 :=
  facRun_join rfl rfl facCert22 facCert23

private lemma facJoin6145_512 : facRun 6145 512 252365 = 232996 :=
  facRun_join rfl rfl facCert24 facCert25

private lemma facJoin6657_512 : facRun 6657 512 232996 = 223310 :=
  facRun_join rfl rfl facCert26 facCert27

private lemma facJoin7169_512 : facRun 7169 512 223310 = 51343 :=
  facRun_join rfl rfl facCert28 facCert29

private lemma facJoin7681_512 : facRun 7681 512 51343 = 107986 :=
  facRun_join rfl rfl facCert30 facCert31

private lemma facJoin8193_512 : facRun 8193 512 107986 = 142797 :=
  facRun_join rfl rfl facCert32 facCert33

private lemma facJoin8705_512 : facRun 8705 512 142797 = 163877 :=
  facRun_join rfl rfl facCert34 facCert35

private lemma facJoin9217_512 : facRun 9217 512 163877 = 88610 :=
  facRun_join rfl rfl facCert36 facCert37

private lemma facJoin9729_512 : facRun 9729 512 88610 = 2662 :=
  facRun_join rfl rfl facCert38 facCert39

private lemma facJoin10241_512 : facRun 10241 512 2662 = 137134 :=
  facRun_join rfl rfl facCert40 facCert41

private lemma facJoin10753_512 : facRun 10753 512 137134 = 316724 :=
  facRun_join rfl rfl facCert42 facCert43

private lemma facJoin11265_512 : facRun 11265 512 316724 = 3979 :=
  facRun_join rfl rfl facCert44 facCert45

private lemma facJoin11777_512 : facRun 11777 512 3979 = 335101 :=
  facRun_join rfl rfl facCert46 facCert47

private lemma facJoin12289_512 : facRun 12289 512 335101 = 190492 :=
  facRun_join rfl rfl facCert48 facCert49

private lemma facJoin12801_512 : facRun 12801 512 190492 = 28316 :=
  facRun_join rfl rfl facCert50 facCert51

private lemma facJoin13313_512 : facRun 13313 512 28316 = 945 :=
  facRun_join rfl rfl facCert52 facCert53

private lemma facJoin13825_512 : facRun 13825 512 945 = 249413 :=
  facRun_join rfl rfl facCert54 facCert55

private lemma facJoin14337_512 : facRun 14337 512 249413 = 172769 :=
  facRun_join rfl rfl facCert56 facCert57

private lemma facJoin14849_512 : facRun 14849 512 172769 = 248103 :=
  facRun_join rfl rfl facCert58 facCert59

private lemma facJoin15361_512 : facRun 15361 512 248103 = 317446 :=
  facRun_join rfl rfl facCert60 facCert61

private lemma facJoin15873_512 : facRun 15873 512 317446 = 347764 :=
  facRun_join rfl rfl facCert62 facCert63

private lemma facJoin16385_512 : facRun 16385 512 347764 = 228216 :=
  facRun_join rfl rfl facCert64 facCert65

private lemma facJoin16897_512 : facRun 16897 512 228216 = 77912 :=
  facRun_join rfl rfl facCert66 facCert67

private lemma facJoin17409_512 : facRun 17409 512 77912 = 147474 :=
  facRun_join rfl rfl facCert68 facCert69

private lemma facJoin17921_512 : facRun 17921 512 147474 = 252414 :=
  facRun_join rfl rfl facCert70 facCert71

private lemma facJoin18433_512 : facRun 18433 512 252414 = 334525 :=
  facRun_join rfl rfl facCert72 facCert73

private lemma facJoin18945_512 : facRun 18945 512 334525 = 145308 :=
  facRun_join rfl rfl facCert74 facCert75

private lemma facJoin19457_512 : facRun 19457 512 145308 = 324447 :=
  facRun_join rfl rfl facCert76 facCert77

private lemma facJoin19969_512 : facRun 19969 512 324447 = 158357 :=
  facRun_join rfl rfl facCert78 facCert79

private lemma facJoin20481_512 : facRun 20481 512 158357 = 80248 :=
  facRun_join rfl rfl facCert80 facCert81

private lemma facJoin20993_512 : facRun 20993 512 80248 = 107639 :=
  facRun_join rfl rfl facCert82 facCert83

private lemma facJoin21505_512 : facRun 21505 512 107639 = 244642 :=
  facRun_join rfl rfl facCert84 facCert85

private lemma facJoin22017_512 : facRun 22017 512 244642 = 61697 :=
  facRun_join rfl rfl facCert86 facCert87

private lemma facJoin22529_512 : facRun 22529 512 61697 = 48844 :=
  facRun_join rfl rfl facCert88 facCert89

private lemma facJoin23041_512 : facRun 23041 512 48844 = 278662 :=
  facRun_join rfl rfl facCert90 facCert91

private lemma facJoin23553_512 : facRun 23553 512 278662 = 116565 :=
  facRun_join rfl rfl facCert92 facCert93

private lemma facJoin24065_512 : facRun 24065 512 116565 = 338749 :=
  facRun_join rfl rfl facCert94 facCert95

private lemma facJoin24577_512 : facRun 24577 512 338749 = 359841 :=
  facRun_join rfl rfl facCert96 facCert97

private lemma facJoin25089_512 : facRun 25089 512 359841 = 144799 :=
  facRun_join rfl rfl facCert98 facCert99

private lemma facJoin25601_512 : facRun 25601 512 144799 = 125815 :=
  facRun_join rfl rfl facCert100 facCert101

private lemma facJoin26113_512 : facRun 26113 512 125815 = 57680 :=
  facRun_join rfl rfl facCert102 facCert103

private lemma facJoin26625_512 : facRun 26625 512 57680 = 138541 :=
  facRun_join rfl rfl facCert104 facCert105

private lemma facJoin27137_512 : facRun 27137 512 138541 = 39698 :=
  facRun_join rfl rfl facCert106 facCert107

private lemma facJoin27649_512 : facRun 27649 512 39698 = 173759 :=
  facRun_join rfl rfl facCert108 facCert109

private lemma facJoin28161_512 : facRun 28161 512 173759 = 280890 :=
  facRun_join rfl rfl facCert110 facCert111

private lemma facJoin28673_512 : facRun 28673 512 280890 = 160206 :=
  facRun_join rfl rfl facCert112 facCert113

private lemma facJoin29185_512 : facRun 29185 512 160206 = 138662 :=
  facRun_join rfl rfl facCert114 facCert115

private lemma facJoin29697_512 : facRun 29697 512 138662 = 117998 :=
  facRun_join rfl rfl facCert116 facCert117

private lemma facJoin30209_512 : facRun 30209 512 117998 = 333204 :=
  facRun_join rfl rfl facCert118 facCert119

private lemma facJoin30721_512 : facRun 30721 512 333204 = 45508 :=
  facRun_join rfl rfl facCert120 facCert121

private lemma facJoin31233_512 : facRun 31233 512 45508 = 6557 :=
  facRun_join rfl rfl facCert122 facCert123

private lemma facJoin31745_512 : facRun 31745 512 6557 = 97691 :=
  facRun_join rfl rfl facCert124 facCert125

private lemma facJoin32257_512 : facRun 32257 512 97691 = 297077 :=
  facRun_join rfl rfl facCert126 facCert127

private lemma facJoin32769_512 : facRun 32769 512 297077 = 205775 :=
  facRun_join rfl rfl facCert128 facCert129

private lemma facJoin33281_512 : facRun 33281 512 205775 = 352979 :=
  facRun_join rfl rfl facCert130 facCert131

private lemma facJoin33793_512 : facRun 33793 512 352979 = 364471 :=
  facRun_join rfl rfl facCert132 facCert133

private lemma facJoin34305_512 : facRun 34305 512 364471 = 325136 :=
  facRun_join rfl rfl facCert134 facCert135

private lemma facJoin34817_512 : facRun 34817 512 325136 = 353975 :=
  facRun_join rfl rfl facCert136 facCert137

private lemma facJoin35329_512 : facRun 35329 512 353975 = 239979 :=
  facRun_join rfl rfl facCert138 facCert139

private lemma facJoin35841_512 : facRun 35841 512 239979 = 287192 :=
  facRun_join rfl rfl facCert140 facCert141

private lemma facJoin36353_512 : facRun 36353 512 287192 = 248622 :=
  facRun_join rfl rfl facCert142 facCert143

private lemma facJoin36865_512 : facRun 36865 512 248622 = 131983 :=
  facRun_join rfl rfl facCert144 facCert145

private lemma facJoin37377_512 : facRun 37377 512 131983 = 210047 :=
  facRun_join rfl rfl facCert146 facCert147

private lemma facJoin37889_512 : facRun 37889 512 210047 = 335835 :=
  facRun_join rfl rfl facCert148 facCert149

private lemma facJoin38401_512 : facRun 38401 512 335835 = 331394 :=
  facRun_join rfl rfl facCert150 facCert151

private lemma facJoin38913_512 : facRun 38913 512 331394 = 87742 :=
  facRun_join rfl rfl facCert152 facCert153

private lemma facJoin39425_512 : facRun 39425 512 87742 = 45100 :=
  facRun_join rfl rfl facCert154 facCert155

private lemma facJoin39937_512 : facRun 39937 512 45100 = 65995 :=
  facRun_join rfl rfl facCert156 facCert157

private lemma facJoin40449_512 : facRun 40449 512 65995 = 209838 :=
  facRun_join rfl rfl facCert158 facCert159

private lemma facJoin40961_512 : facRun 40961 512 209838 = 69995 :=
  facRun_join rfl rfl facCert160 facCert161

private lemma facJoin41473_512 : facRun 41473 512 69995 = 222929 :=
  facRun_join rfl rfl facCert162 facCert163

private lemma facJoin41985_512 : facRun 41985 512 222929 = 93840 :=
  facRun_join rfl rfl facCert164 facCert165

private lemma facJoin42497_512 : facRun 42497 512 93840 = 214577 :=
  facRun_join rfl rfl facCert166 facCert167

private lemma facJoin43009_512 : facRun 43009 512 214577 = 15741 :=
  facRun_join rfl rfl facCert168 facCert169

private lemma facJoin43521_512 : facRun 43521 512 15741 = 322462 :=
  facRun_join rfl rfl facCert170 facCert171

private lemma facJoin44033_512 : facRun 44033 512 322462 = 56032 :=
  facRun_join rfl rfl facCert172 facCert173

private lemma facJoin44545_512 : facRun 44545 512 56032 = 320433 :=
  facRun_join rfl rfl facCert174 facCert175

private lemma facJoin45057_512 : facRun 45057 512 320433 = 188247 :=
  facRun_join rfl rfl facCert176 facCert177

private lemma facJoin45569_512 : facRun 45569 512 188247 = 2055 :=
  facRun_join rfl rfl facCert178 facCert179

private lemma facJoin46081_512 : facRun 46081 512 2055 = 270497 :=
  facRun_join rfl rfl facCert180 facCert181

private lemma facJoin46593_512 : facRun 46593 512 270497 = 46499 :=
  facRun_join rfl rfl facCert182 facCert183

private lemma facJoin47105_512 : facRun 47105 512 46499 = 16113 :=
  facRun_join rfl rfl facCert184 facCert185

private lemma facJoin47617_512 : facRun 47617 512 16113 = 146221 :=
  facRun_join rfl rfl facCert186 facCert187

private lemma facJoin48129_512 : facRun 48129 512 146221 = 362006 :=
  facRun_join rfl rfl facCert188 facCert189

private lemma facJoin48641_512 : facRun 48641 512 362006 = 302425 :=
  facRun_join rfl rfl facCert190 facCert191

private lemma facJoin49153_512 : facRun 49153 512 302425 = 172256 :=
  facRun_join rfl rfl facCert192 facCert193

private lemma facJoin49665_512 : facRun 49665 512 172256 = 35929 :=
  facRun_join rfl rfl facCert194 facCert195

private lemma facJoin50177_512 : facRun 50177 512 35929 = 22196 :=
  facRun_join rfl rfl facCert196 facCert197

private lemma facJoin50689_512 : facRun 50689 512 22196 = 263283 :=
  facRun_join rfl rfl facCert198 facCert199

private lemma facJoin51201_512 : facRun 51201 512 263283 = 102462 :=
  facRun_join rfl rfl facCert200 facCert201

private lemma facJoin51713_512 : facRun 51713 512 102462 = 160020 :=
  facRun_join rfl rfl facCert202 facCert203

private lemma facJoin52225_512 : facRun 52225 512 160020 = 1049 :=
  facRun_join rfl rfl facCert204 facCert205

private lemma facJoin52737_512 : facRun 52737 512 1049 = 5156 :=
  facRun_join rfl rfl facCert206 facCert207

private lemma facJoin53249_512 : facRun 53249 512 5156 = 291269 :=
  facRun_join rfl rfl facCert208 facCert209

private lemma facJoin53761_512 : facRun 53761 512 291269 = 180636 :=
  facRun_join rfl rfl facCert210 facCert211

private lemma facJoin54273_512 : facRun 54273 512 180636 = 196667 :=
  facRun_join rfl rfl facCert212 facCert213

private lemma facJoin54785_512 : facRun 54785 512 196667 = 337197 :=
  facRun_join rfl rfl facCert214 facCert215

private lemma facJoin55297_512 : facRun 55297 512 337197 = 209397 :=
  facRun_join rfl rfl facCert216 facCert217

private lemma facJoin55809_512 : facRun 55809 512 209397 = 188832 :=
  facRun_join rfl rfl facCert218 facCert219

private lemma facJoin56321_512 : facRun 56321 512 188832 = 4387 :=
  facRun_join rfl rfl facCert220 facCert221

private lemma facJoin56833_512 : facRun 56833 512 4387 = 84455 :=
  facRun_join rfl rfl facCert222 facCert223

private lemma facJoin57345_512 : facRun 57345 512 84455 = 300889 :=
  facRun_join rfl rfl facCert224 facCert225

private lemma facJoin57857_512 : facRun 57857 512 300889 = 358127 :=
  facRun_join rfl rfl facCert226 facCert227

private lemma facJoin58369_512 : facRun 58369 512 358127 = 227921 :=
  facRun_join rfl rfl facCert228 facCert229

private lemma facJoin58881_512 : facRun 58881 512 227921 = 11553 :=
  facRun_join rfl rfl facCert230 facCert231

private lemma facJoin59393_512 : facRun 59393 512 11553 = 263753 :=
  facRun_join rfl rfl facCert232 facCert233

private lemma facJoin59905_512 : facRun 59905 512 263753 = 22185 :=
  facRun_join rfl rfl facCert234 facCert235

private lemma facJoin60417_512 : facRun 60417 512 22185 = 352912 :=
  facRun_join rfl rfl facCert236 facCert237

private lemma facJoin60929_512 : facRun 60929 512 352912 = 243849 :=
  facRun_join rfl rfl facCert238 facCert239

private lemma facJoin61441_512 : facRun 61441 512 243849 = 233688 :=
  facRun_join rfl rfl facCert240 facCert241

private lemma facJoin61953_512 : facRun 61953 512 233688 = 124441 :=
  facRun_join rfl rfl facCert242 facCert243

private lemma facJoin1_1024 : facRun 1 1024 1 = 206656 :=
  facRun_join rfl rfl facJoin1_512 facJoin513_512

private lemma facJoin1025_1024 : facRun 1025 1024 206656 = 97575 :=
  facRun_join rfl rfl facJoin1025_512 facJoin1537_512

private lemma facJoin2049_1024 : facRun 2049 1024 97575 = 89875 :=
  facRun_join rfl rfl facJoin2049_512 facJoin2561_512

private lemma facJoin3073_1024 : facRun 3073 1024 89875 = 88167 :=
  facRun_join rfl rfl facJoin3073_512 facJoin3585_512

private lemma facJoin4097_1024 : facRun 4097 1024 88167 = 20155 :=
  facRun_join rfl rfl facJoin4097_512 facJoin4609_512

private lemma facJoin5121_1024 : facRun 5121 1024 20155 = 252365 :=
  facRun_join rfl rfl facJoin5121_512 facJoin5633_512

private lemma facJoin6145_1024 : facRun 6145 1024 252365 = 223310 :=
  facRun_join rfl rfl facJoin6145_512 facJoin6657_512

private lemma facJoin7169_1024 : facRun 7169 1024 223310 = 107986 :=
  facRun_join rfl rfl facJoin7169_512 facJoin7681_512

private lemma facJoin8193_1024 : facRun 8193 1024 107986 = 163877 :=
  facRun_join rfl rfl facJoin8193_512 facJoin8705_512

private lemma facJoin9217_1024 : facRun 9217 1024 163877 = 2662 :=
  facRun_join rfl rfl facJoin9217_512 facJoin9729_512

private lemma facJoin10241_1024 : facRun 10241 1024 2662 = 316724 :=
  facRun_join rfl rfl facJoin10241_512 facJoin10753_512

private lemma facJoin11265_1024 : facRun 11265 1024 316724 = 335101 :=
  facRun_join rfl rfl facJoin11265_512 facJoin11777_512

private lemma facJoin12289_1024 : facRun 12289 1024 335101 = 28316 :=
  facRun_join rfl rfl facJoin12289_512 facJoin12801_512

private lemma facJoin13313_1024 : facRun 13313 1024 28316 = 249413 :=
  facRun_join rfl rfl facJoin13313_512 facJoin13825_512

private lemma facJoin14337_1024 : facRun 14337 1024 249413 = 248103 :=
  facRun_join rfl rfl facJoin14337_512 facJoin14849_512

private lemma facJoin15361_1024 : facRun 15361 1024 248103 = 347764 :=
  facRun_join rfl rfl facJoin15361_512 facJoin15873_512

private lemma facJoin16385_1024 : facRun 16385 1024 347764 = 77912 :=
  facRun_join rfl rfl facJoin16385_512 facJoin16897_512

private lemma facJoin17409_1024 : facRun 17409 1024 77912 = 252414 :=
  facRun_join rfl rfl facJoin17409_512 facJoin17921_512

private lemma facJoin18433_1024 : facRun 18433 1024 252414 = 145308 :=
  facRun_join rfl rfl facJoin18433_512 facJoin18945_512

private lemma facJoin19457_1024 : facRun 19457 1024 145308 = 158357 :=
  facRun_join rfl rfl facJoin19457_512 facJoin19969_512

private lemma facJoin20481_1024 : facRun 20481 1024 158357 = 107639 :=
  facRun_join rfl rfl facJoin20481_512 facJoin20993_512

private lemma facJoin21505_1024 : facRun 21505 1024 107639 = 61697 :=
  facRun_join rfl rfl facJoin21505_512 facJoin22017_512

private lemma facJoin22529_1024 : facRun 22529 1024 61697 = 278662 :=
  facRun_join rfl rfl facJoin22529_512 facJoin23041_512

private lemma facJoin23553_1024 : facRun 23553 1024 278662 = 338749 :=
  facRun_join rfl rfl facJoin23553_512 facJoin24065_512

private lemma facJoin24577_1024 : facRun 24577 1024 338749 = 144799 :=
  facRun_join rfl rfl facJoin24577_512 facJoin25089_512

private lemma facJoin25601_1024 : facRun 25601 1024 144799 = 57680 :=
  facRun_join rfl rfl facJoin25601_512 facJoin26113_512

private lemma facJoin26625_1024 : facRun 26625 1024 57680 = 39698 :=
  facRun_join rfl rfl facJoin26625_512 facJoin27137_512

private lemma facJoin27649_1024 : facRun 27649 1024 39698 = 280890 :=
  facRun_join rfl rfl facJoin27649_512 facJoin28161_512

private lemma facJoin28673_1024 : facRun 28673 1024 280890 = 138662 :=
  facRun_join rfl rfl facJoin28673_512 facJoin29185_512

private lemma facJoin29697_1024 : facRun 29697 1024 138662 = 333204 :=
  facRun_join rfl rfl facJoin29697_512 facJoin30209_512

private lemma facJoin30721_1024 : facRun 30721 1024 333204 = 6557 :=
  facRun_join rfl rfl facJoin30721_512 facJoin31233_512

private lemma facJoin31745_1024 : facRun 31745 1024 6557 = 297077 :=
  facRun_join rfl rfl facJoin31745_512 facJoin32257_512

private lemma facJoin32769_1024 : facRun 32769 1024 297077 = 352979 :=
  facRun_join rfl rfl facJoin32769_512 facJoin33281_512

private lemma facJoin33793_1024 : facRun 33793 1024 352979 = 325136 :=
  facRun_join rfl rfl facJoin33793_512 facJoin34305_512

private lemma facJoin34817_1024 : facRun 34817 1024 325136 = 239979 :=
  facRun_join rfl rfl facJoin34817_512 facJoin35329_512

private lemma facJoin35841_1024 : facRun 35841 1024 239979 = 248622 :=
  facRun_join rfl rfl facJoin35841_512 facJoin36353_512

private lemma facJoin36865_1024 : facRun 36865 1024 248622 = 210047 :=
  facRun_join rfl rfl facJoin36865_512 facJoin37377_512

private lemma facJoin37889_1024 : facRun 37889 1024 210047 = 331394 :=
  facRun_join rfl rfl facJoin37889_512 facJoin38401_512

private lemma facJoin38913_1024 : facRun 38913 1024 331394 = 45100 :=
  facRun_join rfl rfl facJoin38913_512 facJoin39425_512

private lemma facJoin39937_1024 : facRun 39937 1024 45100 = 209838 :=
  facRun_join rfl rfl facJoin39937_512 facJoin40449_512

private lemma facJoin40961_1024 : facRun 40961 1024 209838 = 222929 :=
  facRun_join rfl rfl facJoin40961_512 facJoin41473_512

private lemma facJoin41985_1024 : facRun 41985 1024 222929 = 214577 :=
  facRun_join rfl rfl facJoin41985_512 facJoin42497_512

private lemma facJoin43009_1024 : facRun 43009 1024 214577 = 322462 :=
  facRun_join rfl rfl facJoin43009_512 facJoin43521_512

private lemma facJoin44033_1024 : facRun 44033 1024 322462 = 320433 :=
  facRun_join rfl rfl facJoin44033_512 facJoin44545_512

private lemma facJoin45057_1024 : facRun 45057 1024 320433 = 2055 :=
  facRun_join rfl rfl facJoin45057_512 facJoin45569_512

private lemma facJoin46081_1024 : facRun 46081 1024 2055 = 46499 :=
  facRun_join rfl rfl facJoin46081_512 facJoin46593_512

private lemma facJoin47105_1024 : facRun 47105 1024 46499 = 146221 :=
  facRun_join rfl rfl facJoin47105_512 facJoin47617_512

private lemma facJoin48129_1024 : facRun 48129 1024 146221 = 302425 :=
  facRun_join rfl rfl facJoin48129_512 facJoin48641_512

private lemma facJoin49153_1024 : facRun 49153 1024 302425 = 35929 :=
  facRun_join rfl rfl facJoin49153_512 facJoin49665_512

private lemma facJoin50177_1024 : facRun 50177 1024 35929 = 263283 :=
  facRun_join rfl rfl facJoin50177_512 facJoin50689_512

private lemma facJoin51201_1024 : facRun 51201 1024 263283 = 160020 :=
  facRun_join rfl rfl facJoin51201_512 facJoin51713_512

private lemma facJoin52225_1024 : facRun 52225 1024 160020 = 5156 :=
  facRun_join rfl rfl facJoin52225_512 facJoin52737_512

private lemma facJoin53249_1024 : facRun 53249 1024 5156 = 180636 :=
  facRun_join rfl rfl facJoin53249_512 facJoin53761_512

private lemma facJoin54273_1024 : facRun 54273 1024 180636 = 337197 :=
  facRun_join rfl rfl facJoin54273_512 facJoin54785_512

private lemma facJoin55297_1024 : facRun 55297 1024 337197 = 188832 :=
  facRun_join rfl rfl facJoin55297_512 facJoin55809_512

private lemma facJoin56321_1024 : facRun 56321 1024 188832 = 84455 :=
  facRun_join rfl rfl facJoin56321_512 facJoin56833_512

private lemma facJoin57345_1024 : facRun 57345 1024 84455 = 358127 :=
  facRun_join rfl rfl facJoin57345_512 facJoin57857_512

private lemma facJoin58369_1024 : facRun 58369 1024 358127 = 11553 :=
  facRun_join rfl rfl facJoin58369_512 facJoin58881_512

private lemma facJoin59393_1024 : facRun 59393 1024 11553 = 22185 :=
  facRun_join rfl rfl facJoin59393_512 facJoin59905_512

private lemma facJoin60417_1024 : facRun 60417 1024 22185 = 243849 :=
  facRun_join rfl rfl facJoin60417_512 facJoin60929_512

private lemma facJoin61441_1024 : facRun 61441 1024 243849 = 124441 :=
  facRun_join rfl rfl facJoin61441_512 facJoin61953_512

private lemma facJoin1_2048 : facRun 1 2048 1 = 97575 :=
  facRun_join rfl rfl facJoin1_1024 facJoin1025_1024

private lemma facJoin2049_2048 : facRun 2049 2048 97575 = 88167 :=
  facRun_join rfl rfl facJoin2049_1024 facJoin3073_1024

private lemma facJoin4097_2048 : facRun 4097 2048 88167 = 252365 :=
  facRun_join rfl rfl facJoin4097_1024 facJoin5121_1024

private lemma facJoin6145_2048 : facRun 6145 2048 252365 = 107986 :=
  facRun_join rfl rfl facJoin6145_1024 facJoin7169_1024

private lemma facJoin8193_2048 : facRun 8193 2048 107986 = 2662 :=
  facRun_join rfl rfl facJoin8193_1024 facJoin9217_1024

private lemma facJoin10241_2048 : facRun 10241 2048 2662 = 335101 :=
  facRun_join rfl rfl facJoin10241_1024 facJoin11265_1024

private lemma facJoin12289_2048 : facRun 12289 2048 335101 = 249413 :=
  facRun_join rfl rfl facJoin12289_1024 facJoin13313_1024

private lemma facJoin14337_2048 : facRun 14337 2048 249413 = 347764 :=
  facRun_join rfl rfl facJoin14337_1024 facJoin15361_1024

private lemma facJoin16385_2048 : facRun 16385 2048 347764 = 252414 :=
  facRun_join rfl rfl facJoin16385_1024 facJoin17409_1024

private lemma facJoin18433_2048 : facRun 18433 2048 252414 = 158357 :=
  facRun_join rfl rfl facJoin18433_1024 facJoin19457_1024

private lemma facJoin20481_2048 : facRun 20481 2048 158357 = 61697 :=
  facRun_join rfl rfl facJoin20481_1024 facJoin21505_1024

private lemma facJoin22529_2048 : facRun 22529 2048 61697 = 338749 :=
  facRun_join rfl rfl facJoin22529_1024 facJoin23553_1024

private lemma facJoin24577_2048 : facRun 24577 2048 338749 = 57680 :=
  facRun_join rfl rfl facJoin24577_1024 facJoin25601_1024

private lemma facJoin26625_2048 : facRun 26625 2048 57680 = 280890 :=
  facRun_join rfl rfl facJoin26625_1024 facJoin27649_1024

private lemma facJoin28673_2048 : facRun 28673 2048 280890 = 333204 :=
  facRun_join rfl rfl facJoin28673_1024 facJoin29697_1024

private lemma facJoin30721_2048 : facRun 30721 2048 333204 = 297077 :=
  facRun_join rfl rfl facJoin30721_1024 facJoin31745_1024

private lemma facJoin32769_2048 : facRun 32769 2048 297077 = 325136 :=
  facRun_join rfl rfl facJoin32769_1024 facJoin33793_1024

private lemma facJoin34817_2048 : facRun 34817 2048 325136 = 248622 :=
  facRun_join rfl rfl facJoin34817_1024 facJoin35841_1024

private lemma facJoin36865_2048 : facRun 36865 2048 248622 = 331394 :=
  facRun_join rfl rfl facJoin36865_1024 facJoin37889_1024

private lemma facJoin38913_2048 : facRun 38913 2048 331394 = 209838 :=
  facRun_join rfl rfl facJoin38913_1024 facJoin39937_1024

private lemma facJoin40961_2048 : facRun 40961 2048 209838 = 214577 :=
  facRun_join rfl rfl facJoin40961_1024 facJoin41985_1024

private lemma facJoin43009_2048 : facRun 43009 2048 214577 = 320433 :=
  facRun_join rfl rfl facJoin43009_1024 facJoin44033_1024

private lemma facJoin45057_2048 : facRun 45057 2048 320433 = 46499 :=
  facRun_join rfl rfl facJoin45057_1024 facJoin46081_1024

private lemma facJoin47105_2048 : facRun 47105 2048 46499 = 302425 :=
  facRun_join rfl rfl facJoin47105_1024 facJoin48129_1024

private lemma facJoin49153_2048 : facRun 49153 2048 302425 = 263283 :=
  facRun_join rfl rfl facJoin49153_1024 facJoin50177_1024

private lemma facJoin51201_2048 : facRun 51201 2048 263283 = 5156 :=
  facRun_join rfl rfl facJoin51201_1024 facJoin52225_1024

private lemma facJoin53249_2048 : facRun 53249 2048 5156 = 337197 :=
  facRun_join rfl rfl facJoin53249_1024 facJoin54273_1024

private lemma facJoin55297_2048 : facRun 55297 2048 337197 = 84455 :=
  facRun_join rfl rfl facJoin55297_1024 facJoin56321_1024

private lemma facJoin57345_2048 : facRun 57345 2048 84455 = 11553 :=
  facRun_join rfl rfl facJoin57345_1024 facJoin58369_1024

private lemma facJoin59393_2048 : facRun 59393 2048 11553 = 243849 :=
  facRun_join rfl rfl facJoin59393_1024 facJoin60417_1024

private lemma facJoin61441_1260 : facRun 61441 1260 243849 = 51661 :=
  facRun_join rfl rfl facJoin61441_1024 facCert244

private lemma facJoin1_4096 : facRun 1 4096 1 = 88167 :=
  facRun_join rfl rfl facJoin1_2048 facJoin2049_2048

private lemma facJoin4097_4096 : facRun 4097 4096 88167 = 107986 :=
  facRun_join rfl rfl facJoin4097_2048 facJoin6145_2048

private lemma facJoin8193_4096 : facRun 8193 4096 107986 = 335101 :=
  facRun_join rfl rfl facJoin8193_2048 facJoin10241_2048

private lemma facJoin12289_4096 : facRun 12289 4096 335101 = 347764 :=
  facRun_join rfl rfl facJoin12289_2048 facJoin14337_2048

private lemma facJoin16385_4096 : facRun 16385 4096 347764 = 158357 :=
  facRun_join rfl rfl facJoin16385_2048 facJoin18433_2048

private lemma facJoin20481_4096 : facRun 20481 4096 158357 = 338749 :=
  facRun_join rfl rfl facJoin20481_2048 facJoin22529_2048

private lemma facJoin24577_4096 : facRun 24577 4096 338749 = 280890 :=
  facRun_join rfl rfl facJoin24577_2048 facJoin26625_2048

private lemma facJoin28673_4096 : facRun 28673 4096 280890 = 297077 :=
  facRun_join rfl rfl facJoin28673_2048 facJoin30721_2048

private lemma facJoin32769_4096 : facRun 32769 4096 297077 = 248622 :=
  facRun_join rfl rfl facJoin32769_2048 facJoin34817_2048

private lemma facJoin36865_4096 : facRun 36865 4096 248622 = 209838 :=
  facRun_join rfl rfl facJoin36865_2048 facJoin38913_2048

private lemma facJoin40961_4096 : facRun 40961 4096 209838 = 320433 :=
  facRun_join rfl rfl facJoin40961_2048 facJoin43009_2048

private lemma facJoin45057_4096 : facRun 45057 4096 320433 = 302425 :=
  facRun_join rfl rfl facJoin45057_2048 facJoin47105_2048

private lemma facJoin49153_4096 : facRun 49153 4096 302425 = 5156 :=
  facRun_join rfl rfl facJoin49153_2048 facJoin51201_2048

private lemma facJoin53249_4096 : facRun 53249 4096 5156 = 84455 :=
  facRun_join rfl rfl facJoin53249_2048 facJoin55297_2048

private lemma facJoin57345_4096 : facRun 57345 4096 84455 = 243849 :=
  facRun_join rfl rfl facJoin57345_2048 facJoin59393_2048

private lemma facJoin1_8192 : facRun 1 8192 1 = 107986 :=
  facRun_join rfl rfl facJoin1_4096 facJoin4097_4096

private lemma facJoin8193_8192 : facRun 8193 8192 107986 = 347764 :=
  facRun_join rfl rfl facJoin8193_4096 facJoin12289_4096

private lemma facJoin16385_8192 : facRun 16385 8192 347764 = 338749 :=
  facRun_join rfl rfl facJoin16385_4096 facJoin20481_4096

private lemma facJoin24577_8192 : facRun 24577 8192 338749 = 297077 :=
  facRun_join rfl rfl facJoin24577_4096 facJoin28673_4096

private lemma facJoin32769_8192 : facRun 32769 8192 297077 = 209838 :=
  facRun_join rfl rfl facJoin32769_4096 facJoin36865_4096

private lemma facJoin40961_8192 : facRun 40961 8192 209838 = 302425 :=
  facRun_join rfl rfl facJoin40961_4096 facJoin45057_4096

private lemma facJoin49153_8192 : facRun 49153 8192 302425 = 84455 :=
  facRun_join rfl rfl facJoin49153_4096 facJoin53249_4096

private lemma facJoin57345_5356 : facRun 57345 5356 84455 = 51661 :=
  facRun_join rfl rfl facJoin57345_4096 facJoin61441_1260

private lemma facJoin1_16384 : facRun 1 16384 1 = 347764 :=
  facRun_join rfl rfl facJoin1_8192 facJoin8193_8192

private lemma facJoin16385_16384 : facRun 16385 16384 347764 = 297077 :=
  facRun_join rfl rfl facJoin16385_8192 facJoin24577_8192

private lemma facJoin32769_16384 : facRun 32769 16384 297077 = 302425 :=
  facRun_join rfl rfl facJoin32769_8192 facJoin40961_8192

private lemma facJoin49153_13548 : facRun 49153 13548 302425 = 51661 :=
  facRun_join rfl rfl facJoin49153_8192 facJoin57345_5356

private lemma facJoin1_32768 : facRun 1 32768 1 = 297077 :=
  facRun_join rfl rfl facJoin1_16384 facJoin16385_16384

private lemma facJoin32769_29932 : facRun 32769 29932 297077 = 51661 :=
  facRun_join rfl rfl facJoin32769_16384 facJoin49153_13548

private lemma facJoin1_62700 : facRun 1 62700 1 = 51661 :=
  facRun_join rfl rfl facJoin1_32768 facJoin32769_29932

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert0 :
    prepRun 62700 256 (212492, 1) = (342607, 261686) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert1 :
    prepRun 62444 256 (342607, 261686) = (249850, 187213) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert2 :
    prepRun 62188 256 (249850, 187213) = (238315, 126930) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert3 :
    prepRun 61932 256 (238315, 126930) = (34366, 104996) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert4 :
    prepRun 61676 256 (34366, 104996) = (168967, 206187) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert5 :
    prepRun 61420 256 (168967, 206187) = (164971, 114897) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert6 :
    prepRun 61164 256 (164971, 114897) = (265983, 248301) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert7 :
    prepRun 60908 256 (265983, 248301) = (215773, 204717) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert8 :
    prepRun 60652 256 (215773, 204717) = (206096, 335712) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert9 :
    prepRun 60396 256 (206096, 335712) = (330390, 18123) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert10 :
    prepRun 60140 256 (330390, 18123) = (174173, 234226) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert11 :
    prepRun 59884 256 (174173, 234226) = (212852, 263601) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert12 :
    prepRun 59628 256 (212852, 263601) = (255496, 113921) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert13 :
    prepRun 59372 256 (255496, 113921) = (339272, 182393) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert14 :
    prepRun 59116 256 (339272, 182393) = (192279, 68984) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert15 :
    prepRun 58860 256 (192279, 68984) = (126270, 45470) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert16 :
    prepRun 58604 256 (126270, 45470) = (341200, 56896) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert17 :
    prepRun 58348 256 (341200, 56896) = (291085, 20006) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert18 :
    prepRun 58092 256 (291085, 20006) = (93339, 314935) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert19 :
    prepRun 57836 256 (93339, 314935) = (146530, 363125) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert20 :
    prepRun 57580 256 (146530, 363125) = (186291, 84561) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert21 :
    prepRun 57324 256 (186291, 84561) = (79082, 313163) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert22 :
    prepRun 57068 256 (79082, 313163) = (82647, 34157) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert23 :
    prepRun 56812 256 (82647, 34157) = (345610, 305711) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert24 :
    prepRun 56556 256 (345610, 305711) = (308192, 159585) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert25 :
    prepRun 56300 256 (308192, 159585) = (130369, 137082) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert26 :
    prepRun 56044 256 (130369, 137082) = (109562, 195369) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert27 :
    prepRun 55788 256 (109562, 195369) = (317939, 205008) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert28 :
    prepRun 55532 256 (317939, 205008) = (290307, 260081) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert29 :
    prepRun 55276 256 (290307, 260081) = (289411, 220036) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert30 :
    prepRun 55020 256 (289411, 220036) = (288843, 94840) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert31 :
    prepRun 54764 256 (288843, 94840) = (158393, 48292) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert32 :
    prepRun 54508 256 (158393, 48292) = (212286, 266182) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert33 :
    prepRun 54252 256 (212286, 266182) = (2876, 8984) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert34 :
    prepRun 53996 256 (2876, 8984) = (244860, 85951) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert35 :
    prepRun 53740 256 (244860, 85951) = (250540, 3271) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert36 :
    prepRun 53484 256 (250540, 3271) = (108818, 211862) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert37 :
    prepRun 53228 256 (108818, 211862) = (100818, 236149) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert38 :
    prepRun 52972 256 (100818, 236149) = (223485, 30655) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert39 :
    prepRun 52716 256 (223485, 30655) = (174731, 172630) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert40 :
    prepRun 52460 256 (174731, 172630) = (348926, 282312) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert41 :
    prepRun 52204 256 (348926, 282312) = (263120, 210091) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert42 :
    prepRun 51948 256 (263120, 210091) = (215507, 339026) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert43 :
    prepRun 51692 256 (215507, 339026) = (217667, 231289) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert44 :
    prepRun 51436 256 (217667, 231289) = (156420, 129746) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert45 :
    prepRun 51180 256 (156420, 129746) = (325310, 214541) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert46 :
    prepRun 50924 256 (325310, 214541) = (26139, 224093) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert47 :
    prepRun 50668 256 (26139, 224093) = (46050, 142539) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert48 :
    prepRun 50412 256 (46050, 142539) = (229447, 185200) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert49 :
    prepRun 50156 256 (229447, 185200) = (270305, 197279) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert50 :
    prepRun 49900 256 (270305, 197279) = (269396, 189693) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert51 :
    prepRun 49644 256 (269396, 189693) = (127435, 334967) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert52 :
    prepRun 49388 256 (127435, 334967) = (321053, 119748) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert53 :
    prepRun 49132 256 (321053, 119748) = (974, 64856) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert54 :
    prepRun 48876 256 (974, 64856) = (210276, 306705) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert55 :
    prepRun 48620 256 (210276, 306705) = (317015, 349651) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert56 :
    prepRun 48364 256 (317015, 349651) = (147599, 190068) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert57 :
    prepRun 48108 256 (147599, 190068) = (235365, 162624) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert58 :
    prepRun 47852 256 (235365, 162624) = (157739, 291519) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert59 :
    prepRun 47596 256 (157739, 291519) = (357765, 151135) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert60 :
    prepRun 47340 256 (357765, 151135) = (212953, 35992) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert61 :
    prepRun 47084 256 (212953, 35992) = (229262, 167946) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert62 :
    prepRun 46828 256 (229262, 167946) = (118898, 118095) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert63 :
    prepRun 46572 256 (118898, 118095) = (144145, 256712) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert64 :
    prepRun 46316 256 (144145, 256712) = (318, 140708) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert65 :
    prepRun 46060 256 (318, 140708) = (253038, 297978) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert66 :
    prepRun 45804 256 (253038, 297978) = (124080, 14658) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert67 :
    prepRun 45548 256 (124080, 14658) = (25082, 344122) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert68 :
    prepRun 45292 256 (25082, 344122) = (56835, 328480) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert69 :
    prepRun 45036 256 (56835, 328480) = (144698, 138549) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert70 :
    prepRun 44780 256 (144698, 138549) = (120426, 302413) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert71 :
    prepRun 44524 256 (120426, 302413) = (168982, 54373) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert72 :
    prepRun 44268 256 (168982, 54373) = (97298, 102571) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert73 :
    prepRun 44012 256 (97298, 102571) = (52066, 151537) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert74 :
    prepRun 43756 256 (52066, 151537) = (224077, 83238) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert75 :
    prepRun 43500 256 (224077, 83238) = (70822, 42050) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert76 :
    prepRun 43244 256 (70822, 42050) = (337306, 172580) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert77 :
    prepRun 42988 256 (337306, 172580) = (198793, 179865) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert78 :
    prepRun 42732 256 (198793, 179865) = (150792, 79782) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert79 :
    prepRun 42476 256 (150792, 79782) = (245277, 945) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert80 :
    prepRun 42220 256 (245277, 945) = (332554, 31843) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert81 :
    prepRun 41964 256 (332554, 31843) = (109851, 333678) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert82 :
    prepRun 41708 256 (109851, 333678) = (341209, 124801) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert83 :
    prepRun 41452 256 (341209, 124801) = (161282, 74246) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert84 :
    prepRun 41196 256 (161282, 74246) = (354230, 137940) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert85 :
    prepRun 40940 256 (354230, 137940) = (282873, 98598) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert86 :
    prepRun 40684 256 (282873, 98598) = (353849, 156414) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert87 :
    prepRun 40428 256 (353849, 156414) = (318883, 105999) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert88 :
    prepRun 40172 256 (318883, 105999) = (174482, 234748) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert89 :
    prepRun 39916 256 (174482, 234748) = (87255, 20969) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert90 :
    prepRun 39660 256 (87255, 20969) = (41027, 176643) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert91 :
    prepRun 39404 256 (41027, 176643) = (251199, 54412) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert92 :
    prepRun 39148 256 (251199, 54412) = (121314, 236555) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert93 :
    prepRun 38892 256 (121314, 236555) = (163119, 106707) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert94 :
    prepRun 38636 256 (163119, 106707) = (88661, 223732) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert95 :
    prepRun 38380 256 (88661, 223732) = (62928, 38856) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert96 :
    prepRun 38124 256 (62928, 38856) = (50473, 159907) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert97 :
    prepRun 37868 256 (50473, 159907) = (1259, 64786) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert98 :
    prepRun 37612 256 (1259, 64786) = (340879, 349961) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert99 :
    prepRun 37356 256 (340879, 349961) = (101089, 166338) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert100 :
    prepRun 37100 256 (101089, 166338) = (284568, 44714) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert101 :
    prepRun 36844 256 (284568, 44714) = (255738, 299370) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert102 :
    prepRun 36588 256 (255738, 299370) = (340156, 271618) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert103 :
    prepRun 36332 256 (340156, 271618) = (345884, 157640) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert104 :
    prepRun 36076 256 (345884, 157640) = (234223, 188437) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert105 :
    prepRun 35820 256 (234223, 188437) = (94498, 45981) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert106 :
    prepRun 35564 256 (94498, 45981) = (234200, 49658) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert107 :
    prepRun 35308 256 (234200, 49658) = (212224, 247030) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert108 :
    prepRun 35052 256 (212224, 247030) = (233700, 255549) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert109 :
    prepRun 34796 256 (233700, 255549) = (17413, 282941) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert110 :
    prepRun 34540 256 (17413, 282941) = (177659, 33063) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert111 :
    prepRun 34284 256 (177659, 33063) = (169823, 242727) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert112 :
    prepRun 34028 256 (169823, 242727) = (263682, 255224) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert113 :
    prepRun 33772 256 (263682, 255224) = (273464, 36663) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert114 :
    prepRun 33516 256 (273464, 36663) = (136822, 327125) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert115 :
    prepRun 33260 256 (136822, 327125) = (274224, 292927) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert116 :
    prepRun 33004 256 (274224, 292927) = (336412, 80256) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert117 :
    prepRun 32748 256 (336412, 80256) = (67280, 132569) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert118 :
    prepRun 32492 256 (67280, 132569) = (361970, 348525) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert119 :
    prepRun 32236 256 (361970, 348525) = (150864, 134370) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert120 :
    prepRun 31980 256 (150864, 134370) = (320988, 47325) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert121 :
    prepRun 31724 256 (320988, 47325) = (164225, 192689) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert122 :
    prepRun 31468 256 (164225, 192689) = (86940, 108743) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert123 :
    prepRun 31212 256 (86940, 108743) = (203453, 225349) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert124 :
    prepRun 30956 256 (203453, 225349) = (178976, 280283) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert125 :
    prepRun 30700 256 (178976, 280283) = (163086, 892) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert126 :
    prepRun 30444 256 (163086, 892) = (139391, 195023) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert127 :
    prepRun 30188 256 (139391, 195023) = (4973, 185009) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert128 :
    prepRun 29932 256 (4973, 185009) = (240634, 335260) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert129 :
    prepRun 29676 256 (240634, 335260) = (112230, 23896) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert130 :
    prepRun 29420 256 (112230, 23896) = (56221, 60363) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert131 :
    prepRun 29164 256 (56221, 60363) = (316978, 268885) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert132 :
    prepRun 28908 256 (316978, 268885) = (140175, 42828) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert133 :
    prepRun 28652 256 (140175, 42828) = (143039, 60467) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert134 :
    prepRun 28396 256 (143039, 60467) = (354627, 294756) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert135 :
    prepRun 28140 256 (354627, 294756) = (187569, 339433) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert136 :
    prepRun 27884 256 (187569, 339433) = (70813, 174189) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert137 :
    prepRun 27628 256 (70813, 174189) = (233836, 71719) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert138 :
    prepRun 27372 256 (233836, 71719) = (162000, 114904) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert139 :
    prepRun 27116 256 (162000, 114904) = (273511, 134731) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert140 :
    prepRun 26860 256 (273511, 134731) = (252910, 213493) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert141 :
    prepRun 26604 256 (252910, 213493) = (219244, 166766) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert142 :
    prepRun 26348 256 (219244, 166766) = (53635, 355299) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert143 :
    prepRun 26092 256 (53635, 355299) = (49017, 32238) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert144 :
    prepRun 25836 256 (49017, 32238) = (176805, 264412) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert145 :
    prepRun 25580 256 (176805, 264412) = (235889, 215011) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert146 :
    prepRun 25324 256 (235889, 215011) = (4695, 59966) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert147 :
    prepRun 25068 256 (4695, 59966) = (16858, 61599) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert148 :
    prepRun 24812 256 (16858, 61599) = (287641, 146787) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert149 :
    prepRun 24556 256 (287641, 146787) = (300737, 35824) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert150 :
    prepRun 24300 256 (300737, 35824) = (285604, 233148) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert151 :
    prepRun 24044 256 (285604, 233148) = (130976, 241068) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert152 :
    prepRun 23788 256 (130976, 241068) = (97469, 72399) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert153 :
    prepRun 23532 256 (97469, 72399) = (350802, 272037) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert154 :
    prepRun 23276 256 (350802, 272037) = (316249, 56684) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert155 :
    prepRun 23020 256 (316249, 56684) = (47831, 334290) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert156 :
    prepRun 22764 256 (47831, 334290) = (261504, 155039) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert157 :
    prepRun 22508 256 (261504, 155039) = (5377, 211981) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert158 :
    prepRun 22252 256 (5377, 211981) = (164664, 61510) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert159 :
    prepRun 21996 256 (164664, 61510) = (222377, 69652) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert160 :
    prepRun 21740 256 (222377, 69652) = (299258, 302920) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert161 :
    prepRun 21484 256 (299258, 302920) = (108201, 309350) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert162 :
    prepRun 21228 256 (108201, 309350) = (172467, 308651) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert163 :
    prepRun 20972 256 (172467, 308651) = (73398, 11204) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert164 :
    prepRun 20716 256 (73398, 11204) = (76624, 76098) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert165 :
    prepRun 20460 256 (76624, 76098) = (155018, 118471) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert166 :
    prepRun 20204 256 (155018, 118471) = (175354, 26236) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert167 :
    prepRun 19948 256 (175354, 26236) = (270841, 195901) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert168 :
    prepRun 19692 256 (270841, 195901) = (150587, 52391) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert169 :
    prepRun 19436 256 (150587, 52391) = (47428, 94224) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert170 :
    prepRun 19180 256 (47428, 94224) = (137282, 277663) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert171 :
    prepRun 18924 256 (137282, 277663) = (271570, 169705) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert172 :
    prepRun 18668 256 (271570, 169705) = (45210, 311134) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert173 :
    prepRun 18412 256 (45210, 311134) = (5918, 84438) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert174 :
    prepRun 18156 256 (5918, 84438) = (35477, 23258) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert175 :
    prepRun 17900 256 (35477, 23258) = (77575, 312953) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert176 :
    prepRun 17644 256 (77575, 312953) = (344944, 3168) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert177 :
    prepRun 17388 256 (344944, 3168) = (61562, 197841) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert178 :
    prepRun 17132 256 (61562, 197841) = (295935, 308895) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert179 :
    prepRun 16876 256 (295935, 308895) = (71222, 74205) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert180 :
    prepRun 16620 256 (71222, 74205) = (188754, 229587) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert181 :
    prepRun 16364 256 (188754, 229587) = (30944, 119166) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert182 :
    prepRun 16108 256 (30944, 119166) = (172869, 45535) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert183 :
    prepRun 15852 256 (172869, 45535) = (291996, 317289) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert184 :
    prepRun 15596 256 (291996, 317289) = (33400, 23052) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert185 :
    prepRun 15340 256 (33400, 23052) = (226417, 72805) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert186 :
    prepRun 15084 256 (226417, 72805) = (278840, 268268) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert187 :
    prepRun 14828 256 (278840, 268268) = (98630, 89769) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert188 :
    prepRun 14572 256 (98630, 89769) = (324827, 242304) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert189 :
    prepRun 14316 256 (324827, 242304) = (41030, 20208) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert190 :
    prepRun 14060 256 (41030, 20208) = (87628, 165650) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert191 :
    prepRun 13804 256 (87628, 165650) = (98033, 354971) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert192 :
    prepRun 13548 256 (98033, 354971) = (194460, 67748) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert193 :
    prepRun 13292 256 (194460, 67748) = (352550, 184342) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert194 :
    prepRun 13036 256 (352550, 184342) = (47367, 57540) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert195 :
    prepRun 12780 256 (47367, 57540) = (116782, 288964) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert196 :
    prepRun 12524 256 (116782, 288964) = (250050, 126968) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert197 :
    prepRun 12268 256 (250050, 126968) = (22826, 91285) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert198 :
    prepRun 12012 256 (22826, 91285) = (212034, 92784) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert199 :
    prepRun 11756 256 (212034, 92784) = (12813, 93052) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert200 :
    prepRun 11500 256 (12813, 93052) = (51216, 159214) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert201 :
    prepRun 11244 256 (51216, 159214) = (111464, 9843) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert202 :
    prepRun 10988 256 (111464, 9843) = (284452, 44725) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert203 :
    prepRun 10732 256 (284452, 44725) = (163508, 94889) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert204 :
    prepRun 10476 256 (163508, 94889) = (115063, 356983) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert205 :
    prepRun 10220 256 (115063, 356983) = (283979, 70262) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert206 :
    prepRun 9964 256 (283979, 70262) = (27376, 106212) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert207 :
    prepRun 9708 256 (27376, 106212) = (194940, 151795) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert208 :
    prepRun 9452 256 (194940, 151795) = (331721, 14127) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert209 :
    prepRun 9196 256 (331721, 14127) = (199638, 120895) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert210 :
    prepRun 8940 256 (199638, 120895) = (296569, 62883) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert211 :
    prepRun 8684 256 (296569, 62883) = (46864, 110019) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert212 :
    prepRun 8428 256 (46864, 110019) = (208196, 263262) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert213 :
    prepRun 8172 256 (208196, 263262) = (323915, 71038) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert214 :
    prepRun 7916 256 (323915, 71038) = (111174, 138166) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert215 :
    prepRun 7660 256 (111174, 138166) = (148934, 170832) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert216 :
    prepRun 7404 256 (148934, 170832) = (27119, 29058) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert217 :
    prepRun 7148 256 (27119, 29058) = (213464, 188106) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert218 :
    prepRun 6892 256 (213464, 188106) = (241273, 166662) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert219 :
    prepRun 6636 256 (241273, 166662) = (81149, 37228) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert220 :
    prepRun 6380 256 (81149, 37228) = (34150, 92181) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert221 :
    prepRun 6124 256 (34150, 92181) = (44718, 94086) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert222 :
    prepRun 5868 256 (44718, 94086) = (180480, 306651) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert223 :
    prepRun 5612 256 (180480, 306651) = (287368, 46870) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert224 :
    prepRun 5356 256 (287368, 46870) = (345405, 349664) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert225 :
    prepRun 5100 256 (345405, 349664) = (319625, 232090) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert226 :
    prepRun 4844 256 (319625, 232090) = (45165, 78266) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert227 :
    prepRun 4588 256 (45165, 78266) = (167966, 361424) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert228 :
    prepRun 4332 256 (167966, 361424) = (246699, 85431) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert229 :
    prepRun 4076 256 (246699, 85431) = (11177, 319483) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert230 :
    prepRun 3820 256 (11177, 319483) = (169121, 39078) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert231 :
    prepRun 3564 256 (169121, 39078) = (72944, 134047) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert232 :
    prepRun 3308 256 (72944, 134047) = (208228, 93095) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert233 :
    prepRun 3052 256 (208228, 93095) = (193334, 130246) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert234 :
    prepRun 2796 256 (193334, 130246) = (327810, 189088) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert235 :
    prepRun 2540 256 (327810, 189088) = (72931, 37174) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert236 :
    prepRun 2284 256 (72931, 37174) = (175953, 334506) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert237 :
    prepRun 2028 256 (175953, 334506) = (11765, 8652) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert238 :
    prepRun 1772 256 (11765, 8652) = (326355, 131908) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert239 :
    prepRun 1516 256 (326355, 131908) = (244038, 360422) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert240 :
    prepRun 1260 256 (244038, 360422) = (19373, 102583) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert241 :
    prepRun 1004 256 (19373, 102583) = (175098, 260570) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert242 :
    prepRun 748 256 (175098, 260570) = (77815, 171216) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert243 :
    prepRun 492 256 (77815, 171216) = (295035, 230985) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma prepCert244 :
    prepRun 236 236 (295035, 230985) = (1, 159937) := by decide +kernel

private lemma prepJoin62700_512 : prepRun 62700 512 (212492, 1) = (249850, 187213) :=
  prepRun_join rfl rfl prepCert0 prepCert1

private lemma prepJoin62188_512 : prepRun 62188 512 (249850, 187213) = (34366, 104996) :=
  prepRun_join rfl rfl prepCert2 prepCert3

private lemma prepJoin61676_512 : prepRun 61676 512 (34366, 104996) = (164971, 114897) :=
  prepRun_join rfl rfl prepCert4 prepCert5

private lemma prepJoin61164_512 : prepRun 61164 512 (164971, 114897) = (215773, 204717) :=
  prepRun_join rfl rfl prepCert6 prepCert7

private lemma prepJoin60652_512 : prepRun 60652 512 (215773, 204717) = (330390, 18123) :=
  prepRun_join rfl rfl prepCert8 prepCert9

private lemma prepJoin60140_512 : prepRun 60140 512 (330390, 18123) = (212852, 263601) :=
  prepRun_join rfl rfl prepCert10 prepCert11

private lemma prepJoin59628_512 : prepRun 59628 512 (212852, 263601) = (339272, 182393) :=
  prepRun_join rfl rfl prepCert12 prepCert13

private lemma prepJoin59116_512 : prepRun 59116 512 (339272, 182393) = (126270, 45470) :=
  prepRun_join rfl rfl prepCert14 prepCert15

private lemma prepJoin58604_512 : prepRun 58604 512 (126270, 45470) = (291085, 20006) :=
  prepRun_join rfl rfl prepCert16 prepCert17

private lemma prepJoin58092_512 : prepRun 58092 512 (291085, 20006) = (146530, 363125) :=
  prepRun_join rfl rfl prepCert18 prepCert19

private lemma prepJoin57580_512 : prepRun 57580 512 (146530, 363125) = (79082, 313163) :=
  prepRun_join rfl rfl prepCert20 prepCert21

private lemma prepJoin57068_512 : prepRun 57068 512 (79082, 313163) = (345610, 305711) :=
  prepRun_join rfl rfl prepCert22 prepCert23

private lemma prepJoin56556_512 : prepRun 56556 512 (345610, 305711) = (130369, 137082) :=
  prepRun_join rfl rfl prepCert24 prepCert25

private lemma prepJoin56044_512 : prepRun 56044 512 (130369, 137082) = (317939, 205008) :=
  prepRun_join rfl rfl prepCert26 prepCert27

private lemma prepJoin55532_512 : prepRun 55532 512 (317939, 205008) = (289411, 220036) :=
  prepRun_join rfl rfl prepCert28 prepCert29

private lemma prepJoin55020_512 : prepRun 55020 512 (289411, 220036) = (158393, 48292) :=
  prepRun_join rfl rfl prepCert30 prepCert31

private lemma prepJoin54508_512 : prepRun 54508 512 (158393, 48292) = (2876, 8984) :=
  prepRun_join rfl rfl prepCert32 prepCert33

private lemma prepJoin53996_512 : prepRun 53996 512 (2876, 8984) = (250540, 3271) :=
  prepRun_join rfl rfl prepCert34 prepCert35

private lemma prepJoin53484_512 : prepRun 53484 512 (250540, 3271) = (100818, 236149) :=
  prepRun_join rfl rfl prepCert36 prepCert37

private lemma prepJoin52972_512 : prepRun 52972 512 (100818, 236149) = (174731, 172630) :=
  prepRun_join rfl rfl prepCert38 prepCert39

private lemma prepJoin52460_512 : prepRun 52460 512 (174731, 172630) = (263120, 210091) :=
  prepRun_join rfl rfl prepCert40 prepCert41

private lemma prepJoin51948_512 : prepRun 51948 512 (263120, 210091) = (217667, 231289) :=
  prepRun_join rfl rfl prepCert42 prepCert43

private lemma prepJoin51436_512 : prepRun 51436 512 (217667, 231289) = (325310, 214541) :=
  prepRun_join rfl rfl prepCert44 prepCert45

private lemma prepJoin50924_512 : prepRun 50924 512 (325310, 214541) = (46050, 142539) :=
  prepRun_join rfl rfl prepCert46 prepCert47

private lemma prepJoin50412_512 : prepRun 50412 512 (46050, 142539) = (270305, 197279) :=
  prepRun_join rfl rfl prepCert48 prepCert49

private lemma prepJoin49900_512 : prepRun 49900 512 (270305, 197279) = (127435, 334967) :=
  prepRun_join rfl rfl prepCert50 prepCert51

private lemma prepJoin49388_512 : prepRun 49388 512 (127435, 334967) = (974, 64856) :=
  prepRun_join rfl rfl prepCert52 prepCert53

private lemma prepJoin48876_512 : prepRun 48876 512 (974, 64856) = (317015, 349651) :=
  prepRun_join rfl rfl prepCert54 prepCert55

private lemma prepJoin48364_512 : prepRun 48364 512 (317015, 349651) = (235365, 162624) :=
  prepRun_join rfl rfl prepCert56 prepCert57

private lemma prepJoin47852_512 : prepRun 47852 512 (235365, 162624) = (357765, 151135) :=
  prepRun_join rfl rfl prepCert58 prepCert59

private lemma prepJoin47340_512 : prepRun 47340 512 (357765, 151135) = (229262, 167946) :=
  prepRun_join rfl rfl prepCert60 prepCert61

private lemma prepJoin46828_512 : prepRun 46828 512 (229262, 167946) = (144145, 256712) :=
  prepRun_join rfl rfl prepCert62 prepCert63

private lemma prepJoin46316_512 : prepRun 46316 512 (144145, 256712) = (253038, 297978) :=
  prepRun_join rfl rfl prepCert64 prepCert65

private lemma prepJoin45804_512 : prepRun 45804 512 (253038, 297978) = (25082, 344122) :=
  prepRun_join rfl rfl prepCert66 prepCert67

private lemma prepJoin45292_512 : prepRun 45292 512 (25082, 344122) = (144698, 138549) :=
  prepRun_join rfl rfl prepCert68 prepCert69

private lemma prepJoin44780_512 : prepRun 44780 512 (144698, 138549) = (168982, 54373) :=
  prepRun_join rfl rfl prepCert70 prepCert71

private lemma prepJoin44268_512 : prepRun 44268 512 (168982, 54373) = (52066, 151537) :=
  prepRun_join rfl rfl prepCert72 prepCert73

private lemma prepJoin43756_512 : prepRun 43756 512 (52066, 151537) = (70822, 42050) :=
  prepRun_join rfl rfl prepCert74 prepCert75

private lemma prepJoin43244_512 : prepRun 43244 512 (70822, 42050) = (198793, 179865) :=
  prepRun_join rfl rfl prepCert76 prepCert77

private lemma prepJoin42732_512 : prepRun 42732 512 (198793, 179865) = (245277, 945) :=
  prepRun_join rfl rfl prepCert78 prepCert79

private lemma prepJoin42220_512 : prepRun 42220 512 (245277, 945) = (109851, 333678) :=
  prepRun_join rfl rfl prepCert80 prepCert81

private lemma prepJoin41708_512 : prepRun 41708 512 (109851, 333678) = (161282, 74246) :=
  prepRun_join rfl rfl prepCert82 prepCert83

private lemma prepJoin41196_512 : prepRun 41196 512 (161282, 74246) = (282873, 98598) :=
  prepRun_join rfl rfl prepCert84 prepCert85

private lemma prepJoin40684_512 : prepRun 40684 512 (282873, 98598) = (318883, 105999) :=
  prepRun_join rfl rfl prepCert86 prepCert87

private lemma prepJoin40172_512 : prepRun 40172 512 (318883, 105999) = (87255, 20969) :=
  prepRun_join rfl rfl prepCert88 prepCert89

private lemma prepJoin39660_512 : prepRun 39660 512 (87255, 20969) = (251199, 54412) :=
  prepRun_join rfl rfl prepCert90 prepCert91

private lemma prepJoin39148_512 : prepRun 39148 512 (251199, 54412) = (163119, 106707) :=
  prepRun_join rfl rfl prepCert92 prepCert93

private lemma prepJoin38636_512 : prepRun 38636 512 (163119, 106707) = (62928, 38856) :=
  prepRun_join rfl rfl prepCert94 prepCert95

private lemma prepJoin38124_512 : prepRun 38124 512 (62928, 38856) = (1259, 64786) :=
  prepRun_join rfl rfl prepCert96 prepCert97

private lemma prepJoin37612_512 : prepRun 37612 512 (1259, 64786) = (101089, 166338) :=
  prepRun_join rfl rfl prepCert98 prepCert99

private lemma prepJoin37100_512 : prepRun 37100 512 (101089, 166338) = (255738, 299370) :=
  prepRun_join rfl rfl prepCert100 prepCert101

private lemma prepJoin36588_512 : prepRun 36588 512 (255738, 299370) = (345884, 157640) :=
  prepRun_join rfl rfl prepCert102 prepCert103

private lemma prepJoin36076_512 : prepRun 36076 512 (345884, 157640) = (94498, 45981) :=
  prepRun_join rfl rfl prepCert104 prepCert105

private lemma prepJoin35564_512 : prepRun 35564 512 (94498, 45981) = (212224, 247030) :=
  prepRun_join rfl rfl prepCert106 prepCert107

private lemma prepJoin35052_512 : prepRun 35052 512 (212224, 247030) = (17413, 282941) :=
  prepRun_join rfl rfl prepCert108 prepCert109

private lemma prepJoin34540_512 : prepRun 34540 512 (17413, 282941) = (169823, 242727) :=
  prepRun_join rfl rfl prepCert110 prepCert111

private lemma prepJoin34028_512 : prepRun 34028 512 (169823, 242727) = (273464, 36663) :=
  prepRun_join rfl rfl prepCert112 prepCert113

private lemma prepJoin33516_512 : prepRun 33516 512 (273464, 36663) = (274224, 292927) :=
  prepRun_join rfl rfl prepCert114 prepCert115

private lemma prepJoin33004_512 : prepRun 33004 512 (274224, 292927) = (67280, 132569) :=
  prepRun_join rfl rfl prepCert116 prepCert117

private lemma prepJoin32492_512 : prepRun 32492 512 (67280, 132569) = (150864, 134370) :=
  prepRun_join rfl rfl prepCert118 prepCert119

private lemma prepJoin31980_512 : prepRun 31980 512 (150864, 134370) = (164225, 192689) :=
  prepRun_join rfl rfl prepCert120 prepCert121

private lemma prepJoin31468_512 : prepRun 31468 512 (164225, 192689) = (203453, 225349) :=
  prepRun_join rfl rfl prepCert122 prepCert123

private lemma prepJoin30956_512 : prepRun 30956 512 (203453, 225349) = (163086, 892) :=
  prepRun_join rfl rfl prepCert124 prepCert125

private lemma prepJoin30444_512 : prepRun 30444 512 (163086, 892) = (4973, 185009) :=
  prepRun_join rfl rfl prepCert126 prepCert127

private lemma prepJoin29932_512 : prepRun 29932 512 (4973, 185009) = (112230, 23896) :=
  prepRun_join rfl rfl prepCert128 prepCert129

private lemma prepJoin29420_512 : prepRun 29420 512 (112230, 23896) = (316978, 268885) :=
  prepRun_join rfl rfl prepCert130 prepCert131

private lemma prepJoin28908_512 : prepRun 28908 512 (316978, 268885) = (143039, 60467) :=
  prepRun_join rfl rfl prepCert132 prepCert133

private lemma prepJoin28396_512 : prepRun 28396 512 (143039, 60467) = (187569, 339433) :=
  prepRun_join rfl rfl prepCert134 prepCert135

private lemma prepJoin27884_512 : prepRun 27884 512 (187569, 339433) = (233836, 71719) :=
  prepRun_join rfl rfl prepCert136 prepCert137

private lemma prepJoin27372_512 : prepRun 27372 512 (233836, 71719) = (273511, 134731) :=
  prepRun_join rfl rfl prepCert138 prepCert139

private lemma prepJoin26860_512 : prepRun 26860 512 (273511, 134731) = (219244, 166766) :=
  prepRun_join rfl rfl prepCert140 prepCert141

private lemma prepJoin26348_512 : prepRun 26348 512 (219244, 166766) = (49017, 32238) :=
  prepRun_join rfl rfl prepCert142 prepCert143

private lemma prepJoin25836_512 : prepRun 25836 512 (49017, 32238) = (235889, 215011) :=
  prepRun_join rfl rfl prepCert144 prepCert145

private lemma prepJoin25324_512 : prepRun 25324 512 (235889, 215011) = (16858, 61599) :=
  prepRun_join rfl rfl prepCert146 prepCert147

private lemma prepJoin24812_512 : prepRun 24812 512 (16858, 61599) = (300737, 35824) :=
  prepRun_join rfl rfl prepCert148 prepCert149

private lemma prepJoin24300_512 : prepRun 24300 512 (300737, 35824) = (130976, 241068) :=
  prepRun_join rfl rfl prepCert150 prepCert151

private lemma prepJoin23788_512 : prepRun 23788 512 (130976, 241068) = (350802, 272037) :=
  prepRun_join rfl rfl prepCert152 prepCert153

private lemma prepJoin23276_512 : prepRun 23276 512 (350802, 272037) = (47831, 334290) :=
  prepRun_join rfl rfl prepCert154 prepCert155

private lemma prepJoin22764_512 : prepRun 22764 512 (47831, 334290) = (5377, 211981) :=
  prepRun_join rfl rfl prepCert156 prepCert157

private lemma prepJoin22252_512 : prepRun 22252 512 (5377, 211981) = (222377, 69652) :=
  prepRun_join rfl rfl prepCert158 prepCert159

private lemma prepJoin21740_512 : prepRun 21740 512 (222377, 69652) = (108201, 309350) :=
  prepRun_join rfl rfl prepCert160 prepCert161

private lemma prepJoin21228_512 : prepRun 21228 512 (108201, 309350) = (73398, 11204) :=
  prepRun_join rfl rfl prepCert162 prepCert163

private lemma prepJoin20716_512 : prepRun 20716 512 (73398, 11204) = (155018, 118471) :=
  prepRun_join rfl rfl prepCert164 prepCert165

private lemma prepJoin20204_512 : prepRun 20204 512 (155018, 118471) = (270841, 195901) :=
  prepRun_join rfl rfl prepCert166 prepCert167

private lemma prepJoin19692_512 : prepRun 19692 512 (270841, 195901) = (47428, 94224) :=
  prepRun_join rfl rfl prepCert168 prepCert169

private lemma prepJoin19180_512 : prepRun 19180 512 (47428, 94224) = (271570, 169705) :=
  prepRun_join rfl rfl prepCert170 prepCert171

private lemma prepJoin18668_512 : prepRun 18668 512 (271570, 169705) = (5918, 84438) :=
  prepRun_join rfl rfl prepCert172 prepCert173

private lemma prepJoin18156_512 : prepRun 18156 512 (5918, 84438) = (77575, 312953) :=
  prepRun_join rfl rfl prepCert174 prepCert175

private lemma prepJoin17644_512 : prepRun 17644 512 (77575, 312953) = (61562, 197841) :=
  prepRun_join rfl rfl prepCert176 prepCert177

private lemma prepJoin17132_512 : prepRun 17132 512 (61562, 197841) = (71222, 74205) :=
  prepRun_join rfl rfl prepCert178 prepCert179

private lemma prepJoin16620_512 : prepRun 16620 512 (71222, 74205) = (30944, 119166) :=
  prepRun_join rfl rfl prepCert180 prepCert181

private lemma prepJoin16108_512 : prepRun 16108 512 (30944, 119166) = (291996, 317289) :=
  prepRun_join rfl rfl prepCert182 prepCert183

private lemma prepJoin15596_512 : prepRun 15596 512 (291996, 317289) = (226417, 72805) :=
  prepRun_join rfl rfl prepCert184 prepCert185

private lemma prepJoin15084_512 : prepRun 15084 512 (226417, 72805) = (98630, 89769) :=
  prepRun_join rfl rfl prepCert186 prepCert187

private lemma prepJoin14572_512 : prepRun 14572 512 (98630, 89769) = (41030, 20208) :=
  prepRun_join rfl rfl prepCert188 prepCert189

private lemma prepJoin14060_512 : prepRun 14060 512 (41030, 20208) = (98033, 354971) :=
  prepRun_join rfl rfl prepCert190 prepCert191

private lemma prepJoin13548_512 : prepRun 13548 512 (98033, 354971) = (352550, 184342) :=
  prepRun_join rfl rfl prepCert192 prepCert193

private lemma prepJoin13036_512 : prepRun 13036 512 (352550, 184342) = (116782, 288964) :=
  prepRun_join rfl rfl prepCert194 prepCert195

private lemma prepJoin12524_512 : prepRun 12524 512 (116782, 288964) = (22826, 91285) :=
  prepRun_join rfl rfl prepCert196 prepCert197

private lemma prepJoin12012_512 : prepRun 12012 512 (22826, 91285) = (12813, 93052) :=
  prepRun_join rfl rfl prepCert198 prepCert199

private lemma prepJoin11500_512 : prepRun 11500 512 (12813, 93052) = (111464, 9843) :=
  prepRun_join rfl rfl prepCert200 prepCert201

private lemma prepJoin10988_512 : prepRun 10988 512 (111464, 9843) = (163508, 94889) :=
  prepRun_join rfl rfl prepCert202 prepCert203

private lemma prepJoin10476_512 : prepRun 10476 512 (163508, 94889) = (283979, 70262) :=
  prepRun_join rfl rfl prepCert204 prepCert205

private lemma prepJoin9964_512 : prepRun 9964 512 (283979, 70262) = (194940, 151795) :=
  prepRun_join rfl rfl prepCert206 prepCert207

private lemma prepJoin9452_512 : prepRun 9452 512 (194940, 151795) = (199638, 120895) :=
  prepRun_join rfl rfl prepCert208 prepCert209

private lemma prepJoin8940_512 : prepRun 8940 512 (199638, 120895) = (46864, 110019) :=
  prepRun_join rfl rfl prepCert210 prepCert211

private lemma prepJoin8428_512 : prepRun 8428 512 (46864, 110019) = (323915, 71038) :=
  prepRun_join rfl rfl prepCert212 prepCert213

private lemma prepJoin7916_512 : prepRun 7916 512 (323915, 71038) = (148934, 170832) :=
  prepRun_join rfl rfl prepCert214 prepCert215

private lemma prepJoin7404_512 : prepRun 7404 512 (148934, 170832) = (213464, 188106) :=
  prepRun_join rfl rfl prepCert216 prepCert217

private lemma prepJoin6892_512 : prepRun 6892 512 (213464, 188106) = (81149, 37228) :=
  prepRun_join rfl rfl prepCert218 prepCert219

private lemma prepJoin6380_512 : prepRun 6380 512 (81149, 37228) = (44718, 94086) :=
  prepRun_join rfl rfl prepCert220 prepCert221

private lemma prepJoin5868_512 : prepRun 5868 512 (44718, 94086) = (287368, 46870) :=
  prepRun_join rfl rfl prepCert222 prepCert223

private lemma prepJoin5356_512 : prepRun 5356 512 (287368, 46870) = (319625, 232090) :=
  prepRun_join rfl rfl prepCert224 prepCert225

private lemma prepJoin4844_512 : prepRun 4844 512 (319625, 232090) = (167966, 361424) :=
  prepRun_join rfl rfl prepCert226 prepCert227

private lemma prepJoin4332_512 : prepRun 4332 512 (167966, 361424) = (11177, 319483) :=
  prepRun_join rfl rfl prepCert228 prepCert229

private lemma prepJoin3820_512 : prepRun 3820 512 (11177, 319483) = (72944, 134047) :=
  prepRun_join rfl rfl prepCert230 prepCert231

private lemma prepJoin3308_512 : prepRun 3308 512 (72944, 134047) = (193334, 130246) :=
  prepRun_join rfl rfl prepCert232 prepCert233

private lemma prepJoin2796_512 : prepRun 2796 512 (193334, 130246) = (72931, 37174) :=
  prepRun_join rfl rfl prepCert234 prepCert235

private lemma prepJoin2284_512 : prepRun 2284 512 (72931, 37174) = (11765, 8652) :=
  prepRun_join rfl rfl prepCert236 prepCert237

private lemma prepJoin1772_512 : prepRun 1772 512 (11765, 8652) = (244038, 360422) :=
  prepRun_join rfl rfl prepCert238 prepCert239

private lemma prepJoin1260_512 : prepRun 1260 512 (244038, 360422) = (175098, 260570) :=
  prepRun_join rfl rfl prepCert240 prepCert241

private lemma prepJoin748_512 : prepRun 748 512 (175098, 260570) = (295035, 230985) :=
  prepRun_join rfl rfl prepCert242 prepCert243

private lemma prepJoin62700_1024 : prepRun 62700 1024 (212492, 1) = (34366, 104996) :=
  prepRun_join rfl rfl prepJoin62700_512 prepJoin62188_512

private lemma prepJoin61676_1024 : prepRun 61676 1024 (34366, 104996) = (215773, 204717) :=
  prepRun_join rfl rfl prepJoin61676_512 prepJoin61164_512

private lemma prepJoin60652_1024 : prepRun 60652 1024 (215773, 204717) = (212852, 263601) :=
  prepRun_join rfl rfl prepJoin60652_512 prepJoin60140_512

private lemma prepJoin59628_1024 : prepRun 59628 1024 (212852, 263601) = (126270, 45470) :=
  prepRun_join rfl rfl prepJoin59628_512 prepJoin59116_512

private lemma prepJoin58604_1024 : prepRun 58604 1024 (126270, 45470) = (146530, 363125) :=
  prepRun_join rfl rfl prepJoin58604_512 prepJoin58092_512

private lemma prepJoin57580_1024 : prepRun 57580 1024 (146530, 363125) = (345610, 305711) :=
  prepRun_join rfl rfl prepJoin57580_512 prepJoin57068_512

private lemma prepJoin56556_1024 : prepRun 56556 1024 (345610, 305711) = (317939, 205008) :=
  prepRun_join rfl rfl prepJoin56556_512 prepJoin56044_512

private lemma prepJoin55532_1024 : prepRun 55532 1024 (317939, 205008) = (158393, 48292) :=
  prepRun_join rfl rfl prepJoin55532_512 prepJoin55020_512

private lemma prepJoin54508_1024 : prepRun 54508 1024 (158393, 48292) = (250540, 3271) :=
  prepRun_join rfl rfl prepJoin54508_512 prepJoin53996_512

private lemma prepJoin53484_1024 : prepRun 53484 1024 (250540, 3271) = (174731, 172630) :=
  prepRun_join rfl rfl prepJoin53484_512 prepJoin52972_512

private lemma prepJoin52460_1024 : prepRun 52460 1024 (174731, 172630) = (217667, 231289) :=
  prepRun_join rfl rfl prepJoin52460_512 prepJoin51948_512

private lemma prepJoin51436_1024 : prepRun 51436 1024 (217667, 231289) = (46050, 142539) :=
  prepRun_join rfl rfl prepJoin51436_512 prepJoin50924_512

private lemma prepJoin50412_1024 : prepRun 50412 1024 (46050, 142539) = (127435, 334967) :=
  prepRun_join rfl rfl prepJoin50412_512 prepJoin49900_512

private lemma prepJoin49388_1024 : prepRun 49388 1024 (127435, 334967) = (317015, 349651) :=
  prepRun_join rfl rfl prepJoin49388_512 prepJoin48876_512

private lemma prepJoin48364_1024 : prepRun 48364 1024 (317015, 349651) = (357765, 151135) :=
  prepRun_join rfl rfl prepJoin48364_512 prepJoin47852_512

private lemma prepJoin47340_1024 : prepRun 47340 1024 (357765, 151135) = (144145, 256712) :=
  prepRun_join rfl rfl prepJoin47340_512 prepJoin46828_512

private lemma prepJoin46316_1024 : prepRun 46316 1024 (144145, 256712) = (25082, 344122) :=
  prepRun_join rfl rfl prepJoin46316_512 prepJoin45804_512

private lemma prepJoin45292_1024 : prepRun 45292 1024 (25082, 344122) = (168982, 54373) :=
  prepRun_join rfl rfl prepJoin45292_512 prepJoin44780_512

private lemma prepJoin44268_1024 : prepRun 44268 1024 (168982, 54373) = (70822, 42050) :=
  prepRun_join rfl rfl prepJoin44268_512 prepJoin43756_512

private lemma prepJoin43244_1024 : prepRun 43244 1024 (70822, 42050) = (245277, 945) :=
  prepRun_join rfl rfl prepJoin43244_512 prepJoin42732_512

private lemma prepJoin42220_1024 : prepRun 42220 1024 (245277, 945) = (161282, 74246) :=
  prepRun_join rfl rfl prepJoin42220_512 prepJoin41708_512

private lemma prepJoin41196_1024 : prepRun 41196 1024 (161282, 74246) = (318883, 105999) :=
  prepRun_join rfl rfl prepJoin41196_512 prepJoin40684_512

private lemma prepJoin40172_1024 : prepRun 40172 1024 (318883, 105999) = (251199, 54412) :=
  prepRun_join rfl rfl prepJoin40172_512 prepJoin39660_512

private lemma prepJoin39148_1024 : prepRun 39148 1024 (251199, 54412) = (62928, 38856) :=
  prepRun_join rfl rfl prepJoin39148_512 prepJoin38636_512

private lemma prepJoin38124_1024 : prepRun 38124 1024 (62928, 38856) = (101089, 166338) :=
  prepRun_join rfl rfl prepJoin38124_512 prepJoin37612_512

private lemma prepJoin37100_1024 : prepRun 37100 1024 (101089, 166338) = (345884, 157640) :=
  prepRun_join rfl rfl prepJoin37100_512 prepJoin36588_512

private lemma prepJoin36076_1024 : prepRun 36076 1024 (345884, 157640) = (212224, 247030) :=
  prepRun_join rfl rfl prepJoin36076_512 prepJoin35564_512

private lemma prepJoin35052_1024 : prepRun 35052 1024 (212224, 247030) = (169823, 242727) :=
  prepRun_join rfl rfl prepJoin35052_512 prepJoin34540_512

private lemma prepJoin34028_1024 : prepRun 34028 1024 (169823, 242727) = (274224, 292927) :=
  prepRun_join rfl rfl prepJoin34028_512 prepJoin33516_512

private lemma prepJoin33004_1024 : prepRun 33004 1024 (274224, 292927) = (150864, 134370) :=
  prepRun_join rfl rfl prepJoin33004_512 prepJoin32492_512

private lemma prepJoin31980_1024 : prepRun 31980 1024 (150864, 134370) = (203453, 225349) :=
  prepRun_join rfl rfl prepJoin31980_512 prepJoin31468_512

private lemma prepJoin30956_1024 : prepRun 30956 1024 (203453, 225349) = (4973, 185009) :=
  prepRun_join rfl rfl prepJoin30956_512 prepJoin30444_512

private lemma prepJoin29932_1024 : prepRun 29932 1024 (4973, 185009) = (316978, 268885) :=
  prepRun_join rfl rfl prepJoin29932_512 prepJoin29420_512

private lemma prepJoin28908_1024 : prepRun 28908 1024 (316978, 268885) = (187569, 339433) :=
  prepRun_join rfl rfl prepJoin28908_512 prepJoin28396_512

private lemma prepJoin27884_1024 : prepRun 27884 1024 (187569, 339433) = (273511, 134731) :=
  prepRun_join rfl rfl prepJoin27884_512 prepJoin27372_512

private lemma prepJoin26860_1024 : prepRun 26860 1024 (273511, 134731) = (49017, 32238) :=
  prepRun_join rfl rfl prepJoin26860_512 prepJoin26348_512

private lemma prepJoin25836_1024 : prepRun 25836 1024 (49017, 32238) = (16858, 61599) :=
  prepRun_join rfl rfl prepJoin25836_512 prepJoin25324_512

private lemma prepJoin24812_1024 : prepRun 24812 1024 (16858, 61599) = (130976, 241068) :=
  prepRun_join rfl rfl prepJoin24812_512 prepJoin24300_512

private lemma prepJoin23788_1024 : prepRun 23788 1024 (130976, 241068) = (47831, 334290) :=
  prepRun_join rfl rfl prepJoin23788_512 prepJoin23276_512

private lemma prepJoin22764_1024 : prepRun 22764 1024 (47831, 334290) = (222377, 69652) :=
  prepRun_join rfl rfl prepJoin22764_512 prepJoin22252_512

private lemma prepJoin21740_1024 : prepRun 21740 1024 (222377, 69652) = (73398, 11204) :=
  prepRun_join rfl rfl prepJoin21740_512 prepJoin21228_512

private lemma prepJoin20716_1024 : prepRun 20716 1024 (73398, 11204) = (270841, 195901) :=
  prepRun_join rfl rfl prepJoin20716_512 prepJoin20204_512

private lemma prepJoin19692_1024 : prepRun 19692 1024 (270841, 195901) = (271570, 169705) :=
  prepRun_join rfl rfl prepJoin19692_512 prepJoin19180_512

private lemma prepJoin18668_1024 : prepRun 18668 1024 (271570, 169705) = (77575, 312953) :=
  prepRun_join rfl rfl prepJoin18668_512 prepJoin18156_512

private lemma prepJoin17644_1024 : prepRun 17644 1024 (77575, 312953) = (71222, 74205) :=
  prepRun_join rfl rfl prepJoin17644_512 prepJoin17132_512

private lemma prepJoin16620_1024 : prepRun 16620 1024 (71222, 74205) = (291996, 317289) :=
  prepRun_join rfl rfl prepJoin16620_512 prepJoin16108_512

private lemma prepJoin15596_1024 : prepRun 15596 1024 (291996, 317289) = (98630, 89769) :=
  prepRun_join rfl rfl prepJoin15596_512 prepJoin15084_512

private lemma prepJoin14572_1024 : prepRun 14572 1024 (98630, 89769) = (98033, 354971) :=
  prepRun_join rfl rfl prepJoin14572_512 prepJoin14060_512

private lemma prepJoin13548_1024 : prepRun 13548 1024 (98033, 354971) = (116782, 288964) :=
  prepRun_join rfl rfl prepJoin13548_512 prepJoin13036_512

private lemma prepJoin12524_1024 : prepRun 12524 1024 (116782, 288964) = (12813, 93052) :=
  prepRun_join rfl rfl prepJoin12524_512 prepJoin12012_512

private lemma prepJoin11500_1024 : prepRun 11500 1024 (12813, 93052) = (163508, 94889) :=
  prepRun_join rfl rfl prepJoin11500_512 prepJoin10988_512

private lemma prepJoin10476_1024 : prepRun 10476 1024 (163508, 94889) = (194940, 151795) :=
  prepRun_join rfl rfl prepJoin10476_512 prepJoin9964_512

private lemma prepJoin9452_1024 : prepRun 9452 1024 (194940, 151795) = (46864, 110019) :=
  prepRun_join rfl rfl prepJoin9452_512 prepJoin8940_512

private lemma prepJoin8428_1024 : prepRun 8428 1024 (46864, 110019) = (148934, 170832) :=
  prepRun_join rfl rfl prepJoin8428_512 prepJoin7916_512

private lemma prepJoin7404_1024 : prepRun 7404 1024 (148934, 170832) = (81149, 37228) :=
  prepRun_join rfl rfl prepJoin7404_512 prepJoin6892_512

private lemma prepJoin6380_1024 : prepRun 6380 1024 (81149, 37228) = (287368, 46870) :=
  prepRun_join rfl rfl prepJoin6380_512 prepJoin5868_512

private lemma prepJoin5356_1024 : prepRun 5356 1024 (287368, 46870) = (167966, 361424) :=
  prepRun_join rfl rfl prepJoin5356_512 prepJoin4844_512

private lemma prepJoin4332_1024 : prepRun 4332 1024 (167966, 361424) = (72944, 134047) :=
  prepRun_join rfl rfl prepJoin4332_512 prepJoin3820_512

private lemma prepJoin3308_1024 : prepRun 3308 1024 (72944, 134047) = (72931, 37174) :=
  prepRun_join rfl rfl prepJoin3308_512 prepJoin2796_512

private lemma prepJoin2284_1024 : prepRun 2284 1024 (72931, 37174) = (244038, 360422) :=
  prepRun_join rfl rfl prepJoin2284_512 prepJoin1772_512

private lemma prepJoin1260_1024 : prepRun 1260 1024 (244038, 360422) = (295035, 230985) :=
  prepRun_join rfl rfl prepJoin1260_512 prepJoin748_512

private lemma prepJoin62700_2048 : prepRun 62700 2048 (212492, 1) = (215773, 204717) :=
  prepRun_join rfl rfl prepJoin62700_1024 prepJoin61676_1024

private lemma prepJoin60652_2048 : prepRun 60652 2048 (215773, 204717) = (126270, 45470) :=
  prepRun_join rfl rfl prepJoin60652_1024 prepJoin59628_1024

private lemma prepJoin58604_2048 : prepRun 58604 2048 (126270, 45470) = (345610, 305711) :=
  prepRun_join rfl rfl prepJoin58604_1024 prepJoin57580_1024

private lemma prepJoin56556_2048 : prepRun 56556 2048 (345610, 305711) = (158393, 48292) :=
  prepRun_join rfl rfl prepJoin56556_1024 prepJoin55532_1024

private lemma prepJoin54508_2048 : prepRun 54508 2048 (158393, 48292) = (174731, 172630) :=
  prepRun_join rfl rfl prepJoin54508_1024 prepJoin53484_1024

private lemma prepJoin52460_2048 : prepRun 52460 2048 (174731, 172630) = (46050, 142539) :=
  prepRun_join rfl rfl prepJoin52460_1024 prepJoin51436_1024

private lemma prepJoin50412_2048 : prepRun 50412 2048 (46050, 142539) = (317015, 349651) :=
  prepRun_join rfl rfl prepJoin50412_1024 prepJoin49388_1024

private lemma prepJoin48364_2048 : prepRun 48364 2048 (317015, 349651) = (144145, 256712) :=
  prepRun_join rfl rfl prepJoin48364_1024 prepJoin47340_1024

private lemma prepJoin46316_2048 : prepRun 46316 2048 (144145, 256712) = (168982, 54373) :=
  prepRun_join rfl rfl prepJoin46316_1024 prepJoin45292_1024

private lemma prepJoin44268_2048 : prepRun 44268 2048 (168982, 54373) = (245277, 945) :=
  prepRun_join rfl rfl prepJoin44268_1024 prepJoin43244_1024

private lemma prepJoin42220_2048 : prepRun 42220 2048 (245277, 945) = (318883, 105999) :=
  prepRun_join rfl rfl prepJoin42220_1024 prepJoin41196_1024

private lemma prepJoin40172_2048 : prepRun 40172 2048 (318883, 105999) = (62928, 38856) :=
  prepRun_join rfl rfl prepJoin40172_1024 prepJoin39148_1024

private lemma prepJoin38124_2048 : prepRun 38124 2048 (62928, 38856) = (345884, 157640) :=
  prepRun_join rfl rfl prepJoin38124_1024 prepJoin37100_1024

private lemma prepJoin36076_2048 : prepRun 36076 2048 (345884, 157640) = (169823, 242727) :=
  prepRun_join rfl rfl prepJoin36076_1024 prepJoin35052_1024

private lemma prepJoin34028_2048 : prepRun 34028 2048 (169823, 242727) = (150864, 134370) :=
  prepRun_join rfl rfl prepJoin34028_1024 prepJoin33004_1024

private lemma prepJoin31980_2048 : prepRun 31980 2048 (150864, 134370) = (4973, 185009) :=
  prepRun_join rfl rfl prepJoin31980_1024 prepJoin30956_1024

private lemma prepJoin29932_2048 : prepRun 29932 2048 (4973, 185009) = (187569, 339433) :=
  prepRun_join rfl rfl prepJoin29932_1024 prepJoin28908_1024

private lemma prepJoin27884_2048 : prepRun 27884 2048 (187569, 339433) = (49017, 32238) :=
  prepRun_join rfl rfl prepJoin27884_1024 prepJoin26860_1024

private lemma prepJoin25836_2048 : prepRun 25836 2048 (49017, 32238) = (130976, 241068) :=
  prepRun_join rfl rfl prepJoin25836_1024 prepJoin24812_1024

private lemma prepJoin23788_2048 : prepRun 23788 2048 (130976, 241068) = (222377, 69652) :=
  prepRun_join rfl rfl prepJoin23788_1024 prepJoin22764_1024

private lemma prepJoin21740_2048 : prepRun 21740 2048 (222377, 69652) = (270841, 195901) :=
  prepRun_join rfl rfl prepJoin21740_1024 prepJoin20716_1024

private lemma prepJoin19692_2048 : prepRun 19692 2048 (270841, 195901) = (77575, 312953) :=
  prepRun_join rfl rfl prepJoin19692_1024 prepJoin18668_1024

private lemma prepJoin17644_2048 : prepRun 17644 2048 (77575, 312953) = (291996, 317289) :=
  prepRun_join rfl rfl prepJoin17644_1024 prepJoin16620_1024

private lemma prepJoin15596_2048 : prepRun 15596 2048 (291996, 317289) = (98033, 354971) :=
  prepRun_join rfl rfl prepJoin15596_1024 prepJoin14572_1024

private lemma prepJoin13548_2048 : prepRun 13548 2048 (98033, 354971) = (12813, 93052) :=
  prepRun_join rfl rfl prepJoin13548_1024 prepJoin12524_1024

private lemma prepJoin11500_2048 : prepRun 11500 2048 (12813, 93052) = (194940, 151795) :=
  prepRun_join rfl rfl prepJoin11500_1024 prepJoin10476_1024

private lemma prepJoin9452_2048 : prepRun 9452 2048 (194940, 151795) = (148934, 170832) :=
  prepRun_join rfl rfl prepJoin9452_1024 prepJoin8428_1024

private lemma prepJoin7404_2048 : prepRun 7404 2048 (148934, 170832) = (287368, 46870) :=
  prepRun_join rfl rfl prepJoin7404_1024 prepJoin6380_1024

private lemma prepJoin5356_2048 : prepRun 5356 2048 (287368, 46870) = (72944, 134047) :=
  prepRun_join rfl rfl prepJoin5356_1024 prepJoin4332_1024

private lemma prepJoin3308_2048 : prepRun 3308 2048 (72944, 134047) = (244038, 360422) :=
  prepRun_join rfl rfl prepJoin3308_1024 prepJoin2284_1024

private lemma prepJoin1260_1260 : prepRun 1260 1260 (244038, 360422) = (1, 159937) :=
  prepRun_join rfl rfl prepJoin1260_1024 prepCert244

private lemma prepJoin62700_4096 : prepRun 62700 4096 (212492, 1) = (126270, 45470) :=
  prepRun_join rfl rfl prepJoin62700_2048 prepJoin60652_2048

private lemma prepJoin58604_4096 : prepRun 58604 4096 (126270, 45470) = (158393, 48292) :=
  prepRun_join rfl rfl prepJoin58604_2048 prepJoin56556_2048

private lemma prepJoin54508_4096 : prepRun 54508 4096 (158393, 48292) = (46050, 142539) :=
  prepRun_join rfl rfl prepJoin54508_2048 prepJoin52460_2048

private lemma prepJoin50412_4096 : prepRun 50412 4096 (46050, 142539) = (144145, 256712) :=
  prepRun_join rfl rfl prepJoin50412_2048 prepJoin48364_2048

private lemma prepJoin46316_4096 : prepRun 46316 4096 (144145, 256712) = (245277, 945) :=
  prepRun_join rfl rfl prepJoin46316_2048 prepJoin44268_2048

private lemma prepJoin42220_4096 : prepRun 42220 4096 (245277, 945) = (62928, 38856) :=
  prepRun_join rfl rfl prepJoin42220_2048 prepJoin40172_2048

private lemma prepJoin38124_4096 : prepRun 38124 4096 (62928, 38856) = (169823, 242727) :=
  prepRun_join rfl rfl prepJoin38124_2048 prepJoin36076_2048

private lemma prepJoin34028_4096 : prepRun 34028 4096 (169823, 242727) = (4973, 185009) :=
  prepRun_join rfl rfl prepJoin34028_2048 prepJoin31980_2048

private lemma prepJoin29932_4096 : prepRun 29932 4096 (4973, 185009) = (49017, 32238) :=
  prepRun_join rfl rfl prepJoin29932_2048 prepJoin27884_2048

private lemma prepJoin25836_4096 : prepRun 25836 4096 (49017, 32238) = (222377, 69652) :=
  prepRun_join rfl rfl prepJoin25836_2048 prepJoin23788_2048

private lemma prepJoin21740_4096 : prepRun 21740 4096 (222377, 69652) = (77575, 312953) :=
  prepRun_join rfl rfl prepJoin21740_2048 prepJoin19692_2048

private lemma prepJoin17644_4096 : prepRun 17644 4096 (77575, 312953) = (98033, 354971) :=
  prepRun_join rfl rfl prepJoin17644_2048 prepJoin15596_2048

private lemma prepJoin13548_4096 : prepRun 13548 4096 (98033, 354971) = (194940, 151795) :=
  prepRun_join rfl rfl prepJoin13548_2048 prepJoin11500_2048

private lemma prepJoin9452_4096 : prepRun 9452 4096 (194940, 151795) = (287368, 46870) :=
  prepRun_join rfl rfl prepJoin9452_2048 prepJoin7404_2048

private lemma prepJoin5356_4096 : prepRun 5356 4096 (287368, 46870) = (244038, 360422) :=
  prepRun_join rfl rfl prepJoin5356_2048 prepJoin3308_2048

private lemma prepJoin62700_8192 : prepRun 62700 8192 (212492, 1) = (158393, 48292) :=
  prepRun_join rfl rfl prepJoin62700_4096 prepJoin58604_4096

private lemma prepJoin54508_8192 : prepRun 54508 8192 (158393, 48292) = (144145, 256712) :=
  prepRun_join rfl rfl prepJoin54508_4096 prepJoin50412_4096

private lemma prepJoin46316_8192 : prepRun 46316 8192 (144145, 256712) = (62928, 38856) :=
  prepRun_join rfl rfl prepJoin46316_4096 prepJoin42220_4096

private lemma prepJoin38124_8192 : prepRun 38124 8192 (62928, 38856) = (4973, 185009) :=
  prepRun_join rfl rfl prepJoin38124_4096 prepJoin34028_4096

private lemma prepJoin29932_8192 : prepRun 29932 8192 (4973, 185009) = (222377, 69652) :=
  prepRun_join rfl rfl prepJoin29932_4096 prepJoin25836_4096

private lemma prepJoin21740_8192 : prepRun 21740 8192 (222377, 69652) = (98033, 354971) :=
  prepRun_join rfl rfl prepJoin21740_4096 prepJoin17644_4096

private lemma prepJoin13548_8192 : prepRun 13548 8192 (98033, 354971) = (287368, 46870) :=
  prepRun_join rfl rfl prepJoin13548_4096 prepJoin9452_4096

private lemma prepJoin5356_5356 : prepRun 5356 5356 (287368, 46870) = (1, 159937) :=
  prepRun_join rfl rfl prepJoin5356_4096 prepJoin1260_1260

private lemma prepJoin62700_16384 : prepRun 62700 16384 (212492, 1) = (144145, 256712) :=
  prepRun_join rfl rfl prepJoin62700_8192 prepJoin54508_8192

private lemma prepJoin46316_16384 : prepRun 46316 16384 (144145, 256712) = (4973, 185009) :=
  prepRun_join rfl rfl prepJoin46316_8192 prepJoin38124_8192

private lemma prepJoin29932_16384 : prepRun 29932 16384 (4973, 185009) = (98033, 354971) :=
  prepRun_join rfl rfl prepJoin29932_8192 prepJoin21740_8192

private lemma prepJoin13548_13548 : prepRun 13548 13548 (98033, 354971) = (1, 159937) :=
  prepRun_join rfl rfl prepJoin13548_8192 prepJoin5356_5356

private lemma prepJoin62700_32768 : prepRun 62700 32768 (212492, 1) = (4973, 185009) :=
  prepRun_join rfl rfl prepJoin62700_16384 prepJoin46316_16384

private lemma prepJoin29932_29932 : prepRun 29932 29932 (4973, 185009) = (1, 159937) :=
  prepRun_join rfl rfl prepJoin29932_16384 prepJoin13548_13548

private lemma prepJoin62700_62700 : prepRun 62700 62700 (212492, 1) = (1, 159937) :=
  prepRun_join rfl rfl prepJoin62700_32768 prepJoin29932_29932

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert0 :
    bellRun 1 256 (1, 212492, 159937, 0) = (356011, 342607, 265849, 267560) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert1 :
    bellRun 257 256 (356011, 342607, 265849, 267560) = (17221, 249850, 340322, 107853) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert2 :
    bellRun 513 256 (17221, 249850, 340322, 107853) = (316165, 238315, 33008, 148956) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert3 :
    bellRun 769 256 (316165, 238315, 33008, 148956) = (206656, 34366, 54942, 303115) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert4 :
    bellRun 1025 256 (206656, 34366, 54942, 303115) = (163651, 168967, 321348, 3309) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert5 :
    bellRun 1281 256 (163651, 168967, 321348, 3309) = (225711, 164971, 45041, 216630) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert6 :
    bellRun 1537 256 (225711, 164971, 45041, 216630) = (1916, 265983, 279234, 154489) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert7 :
    bellRun 1793 256 (1916, 265983, 279234, 154489) = (97575, 215773, 322818, 157286) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert8 :
    bellRun 2049 256 (97575, 215773, 322818, 157286) = (228980, 206096, 191823, 50594) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert9 :
    bellRun 2305 256 (228980, 206096, 191823, 50594) = (162158, 330390, 141815, 176992) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert10 :
    bellRun 2561 256 (162158, 330390, 141815, 176992) = (103837, 174173, 293309, 342990) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert11 :
    bellRun 2817 256 (103837, 174173, 293309, 342990) = (89875, 212852, 263934, 103105) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert12 :
    bellRun 3073 256 (89875, 212852, 263934, 103105) = (256371, 255496, 46017, 18386) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert13 :
    bellRun 3329 256 (256371, 255496, 46017, 18386) = (70199, 339272, 345142, 279300) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert14 :
    bellRun 3585 256 (70199, 339272, 345142, 279300) = (74868, 192279, 90954, 231834) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert15 :
    bellRun 3841 256 (74868, 192279, 90954, 231834) = (88167, 126270, 114468, 50809) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert16 :
    bellRun 4097 256 (88167, 126270, 114468, 50809) = (32641, 341200, 103042, 275181) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert17 :
    bellRun 4353 256 (32641, 341200, 103042, 275181) = (129695, 291085, 139932, 119925) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert18 :
    bellRun 4609 256 (129695, 291085, 139932, 119925) = (49231, 93339, 212600, 286840) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert19 :
    bellRun 4865 256 (49231, 93339, 212600, 286840) = (20155, 146530, 164410, 91919) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert20 :
    bellRun 5121 256 (20155, 146530, 164410, 91919) = (350866, 186291, 75377, 282490) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert21 :
    bellRun 5377 256 (350866, 186291, 75377, 282490) = (212251, 79082, 214372, 168236) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert22 :
    bellRun 5633 256 (212251, 79082, 214372, 168236) = (7112, 82647, 125781, 12043) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert23 :
    bellRun 5889 256 (7112, 82647, 125781, 12043) = (252365, 345610, 221824, 54556) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert24 :
    bellRun 6145 256 (252365, 345610, 221824, 54556) = (310188, 308192, 353, 289305) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert25 :
    bellRun 6401 256 (310188, 308192, 353, 289305) = (232996, 130369, 22856, 195112) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert26 :
    bellRun 6657 256 (232996, 130369, 22856, 195112) = (181368, 109562, 332166, 103392) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert27 :
    bellRun 6913 256 (181368, 109562, 332166, 103392) = (223310, 317939, 322527, 335730) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert28 :
    bellRun 7169 256 (223310, 317939, 322527, 335730) = (37235, 290307, 267454, 256823) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert29 :
    bellRun 7425 256 (37235, 290307, 267454, 256823) = (51343, 289411, 307499, 132132) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert30 :
    bellRun 7681 256 (51343, 289411, 307499, 132132) = (101716, 288843, 65098, 148377) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert31 :
    bellRun 7937 256 (101716, 288843, 65098, 148377) = (107986, 158393, 111646, 261823) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert32 :
    bellRun 8193 256 (107986, 158393, 111646, 261823) = (290147, 212286, 261353, 116860) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert33 :
    bellRun 8449 256 (290147, 212286, 261353, 116860) = (142797, 2876, 150954, 342893) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert34 :
    bellRun 8705 256 (142797, 2876, 150954, 342893) = (339661, 244860, 73987, 233722) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert35 :
    bellRun 8961 256 (339661, 244860, 73987, 233722) = (163877, 250540, 156667, 350286) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert36 :
    bellRun 9217 256 (163877, 250540, 156667, 350286) = (243056, 108818, 315673, 238798) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert37 :
    bellRun 9473 256 (243056, 108818, 315673, 238798) = (88610, 100818, 291386, 38134) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert38 :
    bellRun 9729 256 (88610, 100818, 291386, 38134) = (39675, 223485, 129283, 191331) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert39 :
    bellRun 9985 256 (39675, 223485, 129283, 191331) = (2662, 174731, 354905, 357591) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert40 :
    bellRun 10241 256 (2662, 174731, 354905, 357591) = (310566, 348926, 245223, 233289) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert41 :
    bellRun 10497 256 (310566, 348926, 245223, 233289) = (137134, 263120, 317444, 215282) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert42 :
    bellRun 10753 256 (137134, 263120, 317444, 215282) = (259266, 215507, 188509, 267088) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert43 :
    bellRun 11009 256 (259266, 215507, 188509, 267088) = (316724, 217667, 296246, 233474) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert44 :
    bellRun 11265 256 (316724, 217667, 296246, 233474) = (319333, 156420, 30192, 189802) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert45 :
    bellRun 11521 256 (319333, 156420, 30192, 189802) = (3979, 325310, 312994, 14345) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert46 :
    bellRun 11777 256 (3979, 325310, 312994, 14345) = (88242, 26139, 303442, 5992) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert47 :
    bellRun 12033 256 (88242, 26139, 303442, 5992) = (335101, 46050, 17399, 148595) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert48 :
    bellRun 12289 256 (335101, 46050, 17399, 148595) = (104872, 229447, 342335, 293517) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert49 :
    bellRun 12545 256 (104872, 229447, 342335, 293517) = (190492, 270305, 330256, 263001) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert50 :
    bellRun 12801 256 (190492, 270305, 330256, 263001) = (246555, 269396, 337842, 354767) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert51 :
    bellRun 13057 256 (246555, 269396, 337842, 354767) = (28316, 127435, 192568, 188989) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert52 :
    bellRun 13313 256 (28316, 127435, 192568, 188989) = (184458, 321053, 40190, 130756) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert53 :
    bellRun 13569 256 (184458, 321053, 40190, 130756) = (945, 974, 95082, 367231) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert54 :
    bellRun 13825 256 (945, 974, 95082, 367231) = (130078, 210276, 220830, 146946) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert55 :
    bellRun 14081 256 (130078, 210276, 220830, 146946) = (249413, 317015, 177884, 201132) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert56 :
    bellRun 14337 256 (249413, 317015, 177884, 201132) = (121442, 147599, 337467, 12016) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert57 :
    bellRun 14593 256 (121442, 147599, 337467, 12016) = (172769, 235365, 364911, 273449) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert58 :
    bellRun 14849 256 (172769, 235365, 364911, 273449) = (2602, 157739, 236016, 329867) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert59 :
    bellRun 15105 256 (2602, 157739, 236016, 329867) = (248103, 357765, 8803, 145689) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert60 :
    bellRun 15361 256 (248103, 357765, 8803, 145689) = (173499, 212953, 123946, 147255) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert61 :
    bellRun 15617 256 (173499, 212953, 123946, 147255) = (317446, 229262, 359589, 268280) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert62 :
    bellRun 15873 256 (317446, 229262, 359589, 268280) = (137703, 118898, 41843, 334879) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert63 :
    bellRun 16129 256 (137703, 118898, 41843, 334879) = (347764, 144145, 270823, 322919) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert64 :
    bellRun 16385 256 (347764, 144145, 270823, 322919) = (309622, 318, 19230, 213044) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert65 :
    bellRun 16641 256 (309622, 318, 19230, 213044) = (228216, 253038, 229557, 282797) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert66 :
    bellRun 16897 256 (228216, 253038, 229557, 282797) = (354197, 124080, 145280, 274857) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert67 :
    bellRun 17153 256 (354197, 124080, 145280, 274857) = (77912, 25082, 183413, 365798) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert68 :
    bellRun 17409 256 (77912, 25082, 183413, 365798) = (313140, 56835, 199055, 308941) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert69 :
    bellRun 17665 256 (313140, 56835, 199055, 308941) = (147474, 144698, 21389, 341112) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert70 :
    bellRun 17921 256 (147474, 144698, 21389, 341112) = (78931, 120426, 225122, 335531) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert71 :
    bellRun 18177 256 (78931, 120426, 225122, 335531) = (252414, 168982, 105565, 4103) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert72 :
    bellRun 18433 256 (252414, 168982, 105565, 4103) = (11344, 97298, 57367, 312636) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert73 :
    bellRun 18689 256 (11344, 97298, 57367, 312636) = (334525, 52066, 8401, 30349) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert74 :
    bellRun 18945 256 (334525, 52066, 8401, 30349) = (330990, 224077, 76700, 203746) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert75 :
    bellRun 19201 256 (330990, 224077, 76700, 203746) = (145308, 70822, 117888, 107732) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert76 :
    bellRun 19457 256 (145308, 70822, 117888, 107732) = (32783, 337306, 354955, 121544) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert77 :
    bellRun 19713 256 (32783, 337306, 354955, 121544) = (324447, 198793, 347670, 119347) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert78 :
    bellRun 19969 256 (324447, 198793, 347670, 119347) = (247544, 150792, 80156, 263056) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert79 :
    bellRun 20225 256 (247544, 150792, 80156, 263056) = (158357, 245277, 158993, 181226) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert80 :
    bellRun 20481 256 (158357, 245277, 158993, 181226) = (144931, 332554, 128095, 145049) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert81 :
    bellRun 20737 256 (144931, 332554, 128095, 145049) = (80248, 109851, 193857, 364339) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert82 :
    bellRun 20993 256 (80248, 109851, 193857, 364339) = (314646, 341209, 35137, 231704) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert83 :
    bellRun 21249 256 (314646, 341209, 35137, 231704) = (107639, 161282, 85692, 103032) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert84 :
    bellRun 21505 256 (107639, 161282, 85692, 103032) = (297776, 354230, 21998, 201927) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert85 :
    bellRun 21761 256 (297776, 354230, 21998, 201927) = (244642, 282873, 61340, 289800) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert86 :
    bellRun 22017 256 (244642, 282873, 61340, 289800) = (175408, 353849, 3524, 149654) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert87 :
    bellRun 22273 256 (175408, 353849, 3524, 149654) = (61697, 318883, 53939, 38760) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert88 :
    bellRun 22529 256 (61697, 318883, 53939, 38760) = (339386, 174482, 292787, 286711) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert89 :
    bellRun 22785 256 (339386, 174482, 292787, 286711) = (48844, 87255, 138969, 44520) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert90 :
    bellRun 23041 256 (48844, 87255, 138969, 44520) = (117474, 41027, 350892, 355967) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert91 :
    bellRun 23297 256 (117474, 41027, 350892, 355967) = (278662, 251199, 105526, 37868) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert92 :
    bellRun 23553 256 (278662, 251199, 105526, 37868) = (92316, 121314, 290980, 175114) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert93 :
    bellRun 23809 256 (92316, 121314, 290980, 175114) = (116565, 163119, 53231, 318298) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert94 :
    bellRun 24065 256 (116565, 163119, 53231, 318298) = (350946, 88661, 303803, 255596) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert95 :
    bellRun 24321 256 (350946, 88661, 303803, 255596) = (338749, 62928, 121082, 100014) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert96 :
    bellRun 24577 256 (338749, 62928, 121082, 100014) = (175351, 50473, 31, 219927) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert97 :
    bellRun 24833 256 (175351, 50473, 31, 219927) = (359841, 1259, 95152, 149220) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert98 :
    bellRun 25089 256 (359841, 1259, 95152, 149220) = (318638, 340879, 177574, 266095) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert99 :
    bellRun 25345 256 (318638, 340879, 177574, 266095) = (144799, 101089, 361197, 74807) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert100 :
    bellRun 25601 256 (144799, 101089, 361197, 74807) = (299893, 284568, 115224, 211608) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert101 :
    bellRun 25857 256 (299893, 284568, 115224, 211608) = (125815, 255738, 228165, 56137) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert102 :
    bellRun 26113 256 (125815, 255738, 228165, 56137) = (98497, 340156, 255917, 320809) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert103 :
    bellRun 26369 256 (98497, 340156, 255917, 320809) = (57680, 345884, 2298, 229920) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert104 :
    bellRun 26625 256 (57680, 345884, 2298, 229920) = (176719, 234223, 339098, 280517) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert105 :
    bellRun 26881 256 (176719, 234223, 339098, 280517) = (138541, 94498, 113957, 27796) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert106 :
    bellRun 27137 256 (138541, 94498, 113957, 27796) = (28027, 234200, 110280, 62387) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert107 :
    bellRun 27393 256 (28027, 234200, 110280, 62387) = (39698, 212224, 280505, 249912) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert108 :
    bellRun 27649 256 (39698, 212224, 280505, 249912) = (26212, 233700, 271986, 249557) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert109 :
    bellRun 27905 256 (26212, 233700, 271986, 249557) = (173759, 17413, 244594, 261384) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert110 :
    bellRun 28161 256 (173759, 17413, 244594, 261384) = (313339, 177659, 126875, 236817) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert111 :
    bellRun 28417 256 (313339, 177659, 126875, 236817) = (280890, 169823, 284808, 323755) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert112 :
    bellRun 28673 256 (280890, 169823, 284808, 323755) = (34587, 263682, 272311, 114771) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert113 :
    bellRun 28929 256 (34587, 263682, 272311, 114771) = (160206, 273464, 123275, 241657) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert114 :
    bellRun 29185 256 (160206, 273464, 123275, 241657) = (65418, 136822, 200410, 191669) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert115 :
    bellRun 29441 256 (65418, 136822, 200410, 191669) = (138662, 274224, 234608, 70635) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert116 :
    bellRun 29697 256 (138662, 274224, 234608, 70635) = (313926, 336412, 79682, 11136) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert117 :
    bellRun 29953 256 (313926, 336412, 79682, 11136) = (117998, 67280, 27369, 184024) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert118 :
    bellRun 30209 256 (117998, 67280, 27369, 184024) = (268409, 361970, 179010, 355361) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert119 :
    bellRun 30465 256 (268409, 361970, 179010, 355361) = (333204, 150864, 25568, 302577) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert120 :
    bellRun 30721 256 (333204, 150864, 25568, 302577) = (30884, 320988, 112613, 21892) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert121 :
    bellRun 30977 256 (30884, 320988, 112613, 21892) = (45508, 164225, 334846, 101566) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert122 :
    bellRun 31233 256 (45508, 164225, 334846, 101566) = (100369, 86940, 51195, 234479) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert123 :
    bellRun 31489 256 (100369, 86940, 51195, 234479) = (6557, 203453, 302186, 191496) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert124 :
    bellRun 31745 256 (6557, 203453, 302186, 191496) = (244049, 178976, 247252, 326239) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert125 :
    bellRun 32001 256 (244049, 178976, 247252, 326239) = (97691, 163086, 159046, 77014) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert126 :
    bellRun 32257 256 (97691, 163086, 159046, 77014) = (349715, 139391, 332512, 128851) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert127 :
    bellRun 32513 256 (349715, 139391, 332512, 128851) = (297077, 4973, 342526, 222863) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert128 :
    bellRun 32769 256 (297077, 4973, 342526, 222863) = (33397, 240634, 192275, 112535) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert129 :
    bellRun 33025 256 (33397, 240634, 192275, 112535) = (205775, 112230, 136042, 95412) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert130 :
    bellRun 33281 256 (205775, 112230, 136042, 95412) = (341895, 56221, 99575, 102777) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert131 :
    bellRun 33537 256 (341895, 56221, 99575, 102777) = (352979, 316978, 258650, 289890) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert132 :
    bellRun 33793 256 (352979, 316978, 258650, 289890) = (319167, 140175, 117110, 277176) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert133 :
    bellRun 34049 256 (319167, 140175, 117110, 277176) = (364471, 143039, 99471, 324777) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert134 :
    bellRun 34305 256 (364471, 143039, 99471, 324777) = (60313, 354627, 232779, 140958) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert135 :
    bellRun 34561 256 (60313, 354627, 232779, 140958) = (325136, 187569, 188102, 129222) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert136 :
    bellRun 34817 256 (325136, 187569, 188102, 129222) = (326122, 70813, 353346, 56656) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert137 :
    bellRun 35073 256 (326122, 70813, 353346, 56656) = (353975, 233836, 88219, 77700) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert138 :
    bellRun 35329 256 (353975, 233836, 88219, 77700) = (172355, 162000, 45034, 156590) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert139 :
    bellRun 35585 256 (172355, 162000, 45034, 156590) = (239979, 273511, 25207, 220474) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert140 :
    bellRun 35841 256 (239979, 273511, 25207, 220474) = (31738, 252910, 314042, 216650) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert141 :
    bellRun 36097 256 (31738, 252910, 314042, 216650) = (287192, 219244, 360769, 181635) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert142 :
    bellRun 36353 256 (287192, 219244, 360769, 181635) = (262978, 53635, 172236, 202922) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert143 :
    bellRun 36609 256 (262978, 53635, 172236, 202922) = (248622, 49017, 127700, 103597) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert144 :
    bellRun 36865 256 (248622, 49017, 127700, 103597) = (194990, 176805, 263123, 227344) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert145 :
    bellRun 37121 256 (194990, 176805, 263123, 227344) = (131983, 235889, 312524, 114511) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert146 :
    bellRun 37377 256 (131983, 235889, 312524, 114511) = (289800, 4695, 99972, 327557) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert147 :
    bellRun 37633 256 (289800, 4695, 99972, 327557) = (210047, 16858, 98339, 365295) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert148 :
    bellRun 37889 256 (210047, 16858, 98339, 365295) = (61841, 287641, 13151, 70401) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert149 :
    bellRun 38145 256 (61841, 287641, 13151, 70401) = (335835, 300737, 124114, 220564) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert150 :
    bellRun 38401 256 (335835, 300737, 124114, 220564) = (176921, 285604, 294387, 93674) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert151 :
    bellRun 38657 256 (176921, 285604, 294387, 93674) = (331394, 130976, 286467, 134137) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert152 :
    bellRun 38913 256 (331394, 130976, 286467, 134137) = (64067, 97469, 87539, 331156) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert153 :
    bellRun 39169 256 (64067, 97469, 87539, 331156) = (87742, 350802, 255498, 217372) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert154 :
    bellRun 39425 256 (87742, 350802, 255498, 217372) = (159561, 316249, 103254, 84595) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert155 :
    bellRun 39681 256 (159561, 316249, 103254, 84595) = (45100, 47831, 193245, 96375) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert156 :
    bellRun 39937 256 (45100, 47831, 193245, 96375) = (156610, 261504, 4899, 246599) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert157 :
    bellRun 40193 256 (156610, 261504, 4899, 246599) = (65995, 5377, 315554, 186786) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert158 :
    bellRun 40449 256 (65995, 5377, 315554, 186786) = (296476, 164664, 98428, 339172) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert159 :
    bellRun 40705 256 (296476, 164664, 98428, 339172) = (209838, 222377, 90286, 34480) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert160 :
    bellRun 40961 256 (209838, 222377, 90286, 34480) = (355812, 299258, 224615, 48768) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert161 :
    bellRun 41217 256 (355812, 299258, 224615, 48768) = (69995, 108201, 218185, 106619) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert162 :
    bellRun 41473 256 (69995, 108201, 218185, 106619) = (366605, 172467, 218884, 103000) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert163 :
    bellRun 41729 256 (366605, 172467, 218884, 103000) = (222929, 73398, 148734, 2426) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert164 :
    bellRun 41985 256 (222929, 73398, 148734, 2426) = (196181, 76624, 83840, 351229) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert165 :
    bellRun 42241 256 (196181, 76624, 83840, 351229) = (93840, 155018, 41467, 161103) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert166 :
    bellRun 42497 256 (93840, 155018, 41467, 161103) = (241498, 175354, 133702, 165498) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert167 :
    bellRun 42753 256 (241498, 175354, 133702, 165498) = (214577, 270841, 331634, 280514) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert168 :
    bellRun 43009 256 (214577, 270841, 331634, 280514) = (226977, 150587, 107547, 10253) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert169 :
    bellRun 43265 256 (226977, 150587, 107547, 10253) = (15741, 47428, 65714, 255798) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert170 :
    bellRun 43521 256 (15741, 47428, 65714, 255798) = (291695, 137282, 249872, 188258) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert171 :
    bellRun 43777 256 (291695, 137282, 249872, 188258) = (322462, 271570, 357830, 330977) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert172 :
    bellRun 44033 256 (322462, 271570, 357830, 330977) = (242990, 45210, 216401, 55653) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert173 :
    bellRun 44289 256 (242990, 45210, 216401, 55653) = (56032, 5918, 75500, 206133) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert174 :
    bellRun 44545 256 (56032, 5918, 75500, 206133) = (183952, 35477, 136680, 231734) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert175 :
    bellRun 44801 256 (183952, 35477, 136680, 231734) = (320433, 77575, 214582, 174145) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert176 :
    bellRun 45057 256 (320433, 77575, 214582, 174145) = (306766, 344944, 156770, 326226) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert177 :
    bellRun 45313 256 (306766, 344944, 156770, 326226) = (188247, 61562, 329694, 128977) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert178 :
    bellRun 45569 256 (188247, 61562, 329694, 128977) = (134907, 295935, 218640, 176890) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert179 :
    bellRun 45825 256 (134907, 295935, 218640, 176890) = (2055, 71222, 85733, 238615) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert180 :
    bellRun 46081 256 (2055, 71222, 85733, 238615) = (217293, 188754, 297948, 309062) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert181 :
    bellRun 46337 256 (217293, 188754, 297948, 309062) = (270497, 30944, 40772, 57633) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert182 :
    bellRun 46593 256 (270497, 30944, 40772, 57633) = (28151, 172869, 114403, 365220) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert183 :
    bellRun 46849 256 (28151, 172869, 114403, 365220) = (46499, 291996, 210246, 189543) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert184 :
    bellRun 47105 256 (46499, 291996, 210246, 189543) = (37019, 33400, 136886, 165833) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert185 :
    bellRun 47361 256 (37019, 33400, 136886, 165833) = (16113, 226417, 87133, 212548) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert186 :
    bellRun 47617 256 (16113, 226417, 87133, 212548) = (341127, 278840, 259267, 20820) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert187 :
    bellRun 47873 256 (341127, 278840, 259267, 20820) = (146221, 98630, 70169, 27067) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert188 :
    bellRun 48129 256 (146221, 98630, 70169, 27067) = (209526, 324827, 285231, 294553) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert189 :
    bellRun 48385 256 (209526, 324827, 285231, 294553) = (362006, 41030, 139730, 287547) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert190 :
    bellRun 48641 256 (362006, 41030, 139730, 287547) = (72755, 87628, 361885, 361618) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert191 :
    bellRun 48897 256 (72755, 87628, 361885, 361618) = (302425, 98033, 172564, 57173) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert192 :
    bellRun 49153 256 (302425, 98033, 172564, 57173) = (115010, 194460, 92190, 171187) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert193 :
    bellRun 49409 256 (115010, 194460, 92190, 171187) = (172256, 352550, 343193, 306580) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert194 :
    bellRun 49665 256 (172256, 352550, 343193, 306580) = (359822, 47367, 102398, 48636) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert195 :
    bellRun 49921 256 (359822, 47367, 102398, 48636) = (35929, 116782, 238571, 10609) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert196 :
    bellRun 50177 256 (35929, 116782, 238571, 10609) = (200398, 250050, 32970, 83294) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert197 :
    bellRun 50433 256 (200398, 250050, 32970, 83294) = (22196, 22826, 68653, 44141) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert198 :
    bellRun 50689 256 (22196, 22826, 68653, 44141) = (343784, 212034, 67154, 125626) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert199 :
    bellRun 50945 256 (343784, 212034, 67154, 125626) = (263283, 12813, 66886, 191786) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert200 :
    bellRun 51201 256 (263283, 12813, 66886, 191786) = (153507, 51216, 724, 266266) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert201 :
    bellRun 51457 256 (153507, 51216, 724, 266266) = (102462, 111464, 150095, 227873) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert202 :
    bellRun 51713 256 (102462, 111464, 150095, 227873) = (281914, 284452, 115213, 68219) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert203 :
    bellRun 51969 256 (281914, 284452, 115213, 68219) = (160020, 163508, 65049, 72549) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert204 :
    bellRun 52225 256 (160020, 163508, 65049, 72549) = (10897, 115063, 170552, 249291) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert205 :
    bellRun 52481 256 (10897, 115063, 170552, 249291) = (1049, 283979, 89676, 24642) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert206 :
    bellRun 52737 256 (1049, 283979, 89676, 24642) = (14300, 27376, 53726, 74614) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert207 :
    bellRun 52993 256 (14300, 27376, 53726, 74614) = (5156, 194940, 8143, 119087) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert208 :
    bellRun 53249 256 (5156, 194940, 8143, 119087) = (327213, 331721, 145811, 282144) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert209 :
    bellRun 53505 256 (327213, 331721, 145811, 282144) = (291269, 199638, 39043, 225122) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert210 :
    bellRun 53761 256 (291269, 199638, 39043, 225122) = (75987, 296569, 97055, 105696) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert211 :
    bellRun 54017 256 (75987, 296569, 97055, 105696) = (180636, 46864, 49919, 322784) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert212 :
    bellRun 54273 256 (180636, 46864, 49919, 322784) = (243819, 208196, 264273, 57406) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert213 :
    bellRun 54529 256 (243819, 208196, 264273, 57406) = (196667, 323915, 88900, 299040) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert214 :
    bellRun 54785 256 (196667, 323915, 88900, 299040) = (220543, 111174, 21772, 5172) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert215 :
    bellRun 55041 256 (220543, 111174, 21772, 5172) = (337197, 148934, 356703, 158286) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert216 :
    bellRun 55297 256 (337197, 148934, 356703, 158286) = (295552, 27119, 130880, 181348) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert217 :
    bellRun 55553 256 (295552, 27119, 130880, 181348) = (209397, 213464, 339429, 117647) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert218 :
    bellRun 55809 256 (209397, 213464, 339429, 117647) = (177441, 241273, 360873, 116448) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert219 :
    bellRun 56065 256 (177441, 241273, 360873, 116448) = (188832, 81149, 122710, 178245) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert220 :
    bellRun 56321 256 (188832, 81149, 122710, 178245) = (327581, 34150, 67757, 275182) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert221 :
    bellRun 56577 256 (327581, 34150, 67757, 275182) = (4387, 44718, 65852, 140105) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert222 :
    bellRun 56833 256 (4387, 44718, 65852, 140105) = (45212, 180480, 220884, 16683) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert223 :
    bellRun 57089 256 (45212, 180480, 220884, 16683) = (84455, 287368, 113068, 119991) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert224 :
    bellRun 57345 256 (84455, 287368, 113068, 119991) = (340636, 345405, 177871, 276698) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert225 :
    bellRun 57601 256 (340636, 345405, 177871, 276698) = (300889, 319625, 295445, 182243) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert226 :
    bellRun 57857 256 (300889, 319625, 295445, 182243) = (131468, 45165, 81672, 185024) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert227 :
    bellRun 58113 256 (131468, 45165, 81672, 185024) = (358127, 167966, 166111, 57324) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert228 :
    bellRun 58369 256 (358127, 167966, 166111, 57324) = (41563, 246699, 74507, 360840) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert229 :
    bellRun 58625 256 (41563, 246699, 74507, 360840) = (227921, 11177, 208052, 216975) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert230 :
    bellRun 58881 256 (227921, 11177, 208052, 216975) = (300695, 169121, 120860, 72502) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert231 :
    bellRun 59137 256 (300695, 169121, 120860, 72502) = (11553, 72944, 25891, 331344) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert232 :
    bellRun 59393 256 (11553, 72944, 25891, 331344) = (234294, 208228, 66843, 228644) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert233 :
    bellRun 59649 256 (234294, 208228, 66843, 228644) = (263753, 193334, 29692, 155975) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert234 :
    bellRun 59905 256 (263753, 193334, 29692, 155975) = (273769, 327810, 338447, 215931) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert235 :
    bellRun 60161 256 (273769, 327810, 338447, 215931) = (22185, 72931, 122764, 200067) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert236 :
    bellRun 60417 256 (22185, 72931, 122764, 200067) = (267584, 175953, 193029, 252503) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert237 :
    bellRun 60673 256 (267584, 175953, 193029, 252503) = (352912, 11765, 151286, 11285) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert238 :
    bellRun 60929 256 (352912, 11765, 151286, 11285) = (348948, 326355, 28030, 313112) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert239 :
    bellRun 61185 256 (348948, 326355, 28030, 313112) = (243849, 244038, 167113, 326843) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert240 :
    bellRun 61441 256 (243849, 244038, 167113, 326843) = (164178, 19373, 57355, 59753) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert241 :
    bellRun 61697 256 (164178, 19373, 57355, 59753) = (233688, 175098, 266965, 277589) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert242 :
    bellRun 61953 256 (233688, 175098, 266965, 277589) = (210305, 77815, 356319, 221359) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert243 :
    bellRun 62209 256 (210305, 77815, 356319, 221359) = (124441, 295035, 296550, 1755) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private lemma bellCert244 :
    bellRun 62465 236 (124441, 295035, 296550, 1755) = (51661, 1, 1, 0) := by decide +kernel

private lemma bellJoin1_512 : bellRun 1 512 (1, 212492, 159937, 0) = (17221, 249850, 340322, 107853) :=
  bellRun_join rfl rfl bellCert0 bellCert1

private lemma bellJoin513_512 : bellRun 513 512 (17221, 249850, 340322, 107853) = (206656, 34366, 54942, 303115) :=
  bellRun_join rfl rfl bellCert2 bellCert3

private lemma bellJoin1025_512 : bellRun 1025 512 (206656, 34366, 54942, 303115) = (225711, 164971, 45041, 216630) :=
  bellRun_join rfl rfl bellCert4 bellCert5

private lemma bellJoin1537_512 : bellRun 1537 512 (225711, 164971, 45041, 216630) = (97575, 215773, 322818, 157286) :=
  bellRun_join rfl rfl bellCert6 bellCert7

private lemma bellJoin2049_512 : bellRun 2049 512 (97575, 215773, 322818, 157286) = (162158, 330390, 141815, 176992) :=
  bellRun_join rfl rfl bellCert8 bellCert9

private lemma bellJoin2561_512 : bellRun 2561 512 (162158, 330390, 141815, 176992) = (89875, 212852, 263934, 103105) :=
  bellRun_join rfl rfl bellCert10 bellCert11

private lemma bellJoin3073_512 : bellRun 3073 512 (89875, 212852, 263934, 103105) = (70199, 339272, 345142, 279300) :=
  bellRun_join rfl rfl bellCert12 bellCert13

private lemma bellJoin3585_512 : bellRun 3585 512 (70199, 339272, 345142, 279300) = (88167, 126270, 114468, 50809) :=
  bellRun_join rfl rfl bellCert14 bellCert15

private lemma bellJoin4097_512 : bellRun 4097 512 (88167, 126270, 114468, 50809) = (129695, 291085, 139932, 119925) :=
  bellRun_join rfl rfl bellCert16 bellCert17

private lemma bellJoin4609_512 : bellRun 4609 512 (129695, 291085, 139932, 119925) = (20155, 146530, 164410, 91919) :=
  bellRun_join rfl rfl bellCert18 bellCert19

private lemma bellJoin5121_512 : bellRun 5121 512 (20155, 146530, 164410, 91919) = (212251, 79082, 214372, 168236) :=
  bellRun_join rfl rfl bellCert20 bellCert21

private lemma bellJoin5633_512 : bellRun 5633 512 (212251, 79082, 214372, 168236) = (252365, 345610, 221824, 54556) :=
  bellRun_join rfl rfl bellCert22 bellCert23

private lemma bellJoin6145_512 : bellRun 6145 512 (252365, 345610, 221824, 54556) = (232996, 130369, 22856, 195112) :=
  bellRun_join rfl rfl bellCert24 bellCert25

private lemma bellJoin6657_512 : bellRun 6657 512 (232996, 130369, 22856, 195112) = (223310, 317939, 322527, 335730) :=
  bellRun_join rfl rfl bellCert26 bellCert27

private lemma bellJoin7169_512 : bellRun 7169 512 (223310, 317939, 322527, 335730) = (51343, 289411, 307499, 132132) :=
  bellRun_join rfl rfl bellCert28 bellCert29

private lemma bellJoin7681_512 : bellRun 7681 512 (51343, 289411, 307499, 132132) = (107986, 158393, 111646, 261823) :=
  bellRun_join rfl rfl bellCert30 bellCert31

private lemma bellJoin8193_512 : bellRun 8193 512 (107986, 158393, 111646, 261823) = (142797, 2876, 150954, 342893) :=
  bellRun_join rfl rfl bellCert32 bellCert33

private lemma bellJoin8705_512 : bellRun 8705 512 (142797, 2876, 150954, 342893) = (163877, 250540, 156667, 350286) :=
  bellRun_join rfl rfl bellCert34 bellCert35

private lemma bellJoin9217_512 : bellRun 9217 512 (163877, 250540, 156667, 350286) = (88610, 100818, 291386, 38134) :=
  bellRun_join rfl rfl bellCert36 bellCert37

private lemma bellJoin9729_512 : bellRun 9729 512 (88610, 100818, 291386, 38134) = (2662, 174731, 354905, 357591) :=
  bellRun_join rfl rfl bellCert38 bellCert39

private lemma bellJoin10241_512 : bellRun 10241 512 (2662, 174731, 354905, 357591) = (137134, 263120, 317444, 215282) :=
  bellRun_join rfl rfl bellCert40 bellCert41

private lemma bellJoin10753_512 : bellRun 10753 512 (137134, 263120, 317444, 215282) = (316724, 217667, 296246, 233474) :=
  bellRun_join rfl rfl bellCert42 bellCert43

private lemma bellJoin11265_512 : bellRun 11265 512 (316724, 217667, 296246, 233474) = (3979, 325310, 312994, 14345) :=
  bellRun_join rfl rfl bellCert44 bellCert45

private lemma bellJoin11777_512 : bellRun 11777 512 (3979, 325310, 312994, 14345) = (335101, 46050, 17399, 148595) :=
  bellRun_join rfl rfl bellCert46 bellCert47

private lemma bellJoin12289_512 : bellRun 12289 512 (335101, 46050, 17399, 148595) = (190492, 270305, 330256, 263001) :=
  bellRun_join rfl rfl bellCert48 bellCert49

private lemma bellJoin12801_512 : bellRun 12801 512 (190492, 270305, 330256, 263001) = (28316, 127435, 192568, 188989) :=
  bellRun_join rfl rfl bellCert50 bellCert51

private lemma bellJoin13313_512 : bellRun 13313 512 (28316, 127435, 192568, 188989) = (945, 974, 95082, 367231) :=
  bellRun_join rfl rfl bellCert52 bellCert53

private lemma bellJoin13825_512 : bellRun 13825 512 (945, 974, 95082, 367231) = (249413, 317015, 177884, 201132) :=
  bellRun_join rfl rfl bellCert54 bellCert55

private lemma bellJoin14337_512 : bellRun 14337 512 (249413, 317015, 177884, 201132) = (172769, 235365, 364911, 273449) :=
  bellRun_join rfl rfl bellCert56 bellCert57

private lemma bellJoin14849_512 : bellRun 14849 512 (172769, 235365, 364911, 273449) = (248103, 357765, 8803, 145689) :=
  bellRun_join rfl rfl bellCert58 bellCert59

private lemma bellJoin15361_512 : bellRun 15361 512 (248103, 357765, 8803, 145689) = (317446, 229262, 359589, 268280) :=
  bellRun_join rfl rfl bellCert60 bellCert61

private lemma bellJoin15873_512 : bellRun 15873 512 (317446, 229262, 359589, 268280) = (347764, 144145, 270823, 322919) :=
  bellRun_join rfl rfl bellCert62 bellCert63

private lemma bellJoin16385_512 : bellRun 16385 512 (347764, 144145, 270823, 322919) = (228216, 253038, 229557, 282797) :=
  bellRun_join rfl rfl bellCert64 bellCert65

private lemma bellJoin16897_512 : bellRun 16897 512 (228216, 253038, 229557, 282797) = (77912, 25082, 183413, 365798) :=
  bellRun_join rfl rfl bellCert66 bellCert67

private lemma bellJoin17409_512 : bellRun 17409 512 (77912, 25082, 183413, 365798) = (147474, 144698, 21389, 341112) :=
  bellRun_join rfl rfl bellCert68 bellCert69

private lemma bellJoin17921_512 : bellRun 17921 512 (147474, 144698, 21389, 341112) = (252414, 168982, 105565, 4103) :=
  bellRun_join rfl rfl bellCert70 bellCert71

private lemma bellJoin18433_512 : bellRun 18433 512 (252414, 168982, 105565, 4103) = (334525, 52066, 8401, 30349) :=
  bellRun_join rfl rfl bellCert72 bellCert73

private lemma bellJoin18945_512 : bellRun 18945 512 (334525, 52066, 8401, 30349) = (145308, 70822, 117888, 107732) :=
  bellRun_join rfl rfl bellCert74 bellCert75

private lemma bellJoin19457_512 : bellRun 19457 512 (145308, 70822, 117888, 107732) = (324447, 198793, 347670, 119347) :=
  bellRun_join rfl rfl bellCert76 bellCert77

private lemma bellJoin19969_512 : bellRun 19969 512 (324447, 198793, 347670, 119347) = (158357, 245277, 158993, 181226) :=
  bellRun_join rfl rfl bellCert78 bellCert79

private lemma bellJoin20481_512 : bellRun 20481 512 (158357, 245277, 158993, 181226) = (80248, 109851, 193857, 364339) :=
  bellRun_join rfl rfl bellCert80 bellCert81

private lemma bellJoin20993_512 : bellRun 20993 512 (80248, 109851, 193857, 364339) = (107639, 161282, 85692, 103032) :=
  bellRun_join rfl rfl bellCert82 bellCert83

private lemma bellJoin21505_512 : bellRun 21505 512 (107639, 161282, 85692, 103032) = (244642, 282873, 61340, 289800) :=
  bellRun_join rfl rfl bellCert84 bellCert85

private lemma bellJoin22017_512 : bellRun 22017 512 (244642, 282873, 61340, 289800) = (61697, 318883, 53939, 38760) :=
  bellRun_join rfl rfl bellCert86 bellCert87

private lemma bellJoin22529_512 : bellRun 22529 512 (61697, 318883, 53939, 38760) = (48844, 87255, 138969, 44520) :=
  bellRun_join rfl rfl bellCert88 bellCert89

private lemma bellJoin23041_512 : bellRun 23041 512 (48844, 87255, 138969, 44520) = (278662, 251199, 105526, 37868) :=
  bellRun_join rfl rfl bellCert90 bellCert91

private lemma bellJoin23553_512 : bellRun 23553 512 (278662, 251199, 105526, 37868) = (116565, 163119, 53231, 318298) :=
  bellRun_join rfl rfl bellCert92 bellCert93

private lemma bellJoin24065_512 : bellRun 24065 512 (116565, 163119, 53231, 318298) = (338749, 62928, 121082, 100014) :=
  bellRun_join rfl rfl bellCert94 bellCert95

private lemma bellJoin24577_512 : bellRun 24577 512 (338749, 62928, 121082, 100014) = (359841, 1259, 95152, 149220) :=
  bellRun_join rfl rfl bellCert96 bellCert97

private lemma bellJoin25089_512 : bellRun 25089 512 (359841, 1259, 95152, 149220) = (144799, 101089, 361197, 74807) :=
  bellRun_join rfl rfl bellCert98 bellCert99

private lemma bellJoin25601_512 : bellRun 25601 512 (144799, 101089, 361197, 74807) = (125815, 255738, 228165, 56137) :=
  bellRun_join rfl rfl bellCert100 bellCert101

private lemma bellJoin26113_512 : bellRun 26113 512 (125815, 255738, 228165, 56137) = (57680, 345884, 2298, 229920) :=
  bellRun_join rfl rfl bellCert102 bellCert103

private lemma bellJoin26625_512 : bellRun 26625 512 (57680, 345884, 2298, 229920) = (138541, 94498, 113957, 27796) :=
  bellRun_join rfl rfl bellCert104 bellCert105

private lemma bellJoin27137_512 : bellRun 27137 512 (138541, 94498, 113957, 27796) = (39698, 212224, 280505, 249912) :=
  bellRun_join rfl rfl bellCert106 bellCert107

private lemma bellJoin27649_512 : bellRun 27649 512 (39698, 212224, 280505, 249912) = (173759, 17413, 244594, 261384) :=
  bellRun_join rfl rfl bellCert108 bellCert109

private lemma bellJoin28161_512 : bellRun 28161 512 (173759, 17413, 244594, 261384) = (280890, 169823, 284808, 323755) :=
  bellRun_join rfl rfl bellCert110 bellCert111

private lemma bellJoin28673_512 : bellRun 28673 512 (280890, 169823, 284808, 323755) = (160206, 273464, 123275, 241657) :=
  bellRun_join rfl rfl bellCert112 bellCert113

private lemma bellJoin29185_512 : bellRun 29185 512 (160206, 273464, 123275, 241657) = (138662, 274224, 234608, 70635) :=
  bellRun_join rfl rfl bellCert114 bellCert115

private lemma bellJoin29697_512 : bellRun 29697 512 (138662, 274224, 234608, 70635) = (117998, 67280, 27369, 184024) :=
  bellRun_join rfl rfl bellCert116 bellCert117

private lemma bellJoin30209_512 : bellRun 30209 512 (117998, 67280, 27369, 184024) = (333204, 150864, 25568, 302577) :=
  bellRun_join rfl rfl bellCert118 bellCert119

private lemma bellJoin30721_512 : bellRun 30721 512 (333204, 150864, 25568, 302577) = (45508, 164225, 334846, 101566) :=
  bellRun_join rfl rfl bellCert120 bellCert121

private lemma bellJoin31233_512 : bellRun 31233 512 (45508, 164225, 334846, 101566) = (6557, 203453, 302186, 191496) :=
  bellRun_join rfl rfl bellCert122 bellCert123

private lemma bellJoin31745_512 : bellRun 31745 512 (6557, 203453, 302186, 191496) = (97691, 163086, 159046, 77014) :=
  bellRun_join rfl rfl bellCert124 bellCert125

private lemma bellJoin32257_512 : bellRun 32257 512 (97691, 163086, 159046, 77014) = (297077, 4973, 342526, 222863) :=
  bellRun_join rfl rfl bellCert126 bellCert127

private lemma bellJoin32769_512 : bellRun 32769 512 (297077, 4973, 342526, 222863) = (205775, 112230, 136042, 95412) :=
  bellRun_join rfl rfl bellCert128 bellCert129

private lemma bellJoin33281_512 : bellRun 33281 512 (205775, 112230, 136042, 95412) = (352979, 316978, 258650, 289890) :=
  bellRun_join rfl rfl bellCert130 bellCert131

private lemma bellJoin33793_512 : bellRun 33793 512 (352979, 316978, 258650, 289890) = (364471, 143039, 99471, 324777) :=
  bellRun_join rfl rfl bellCert132 bellCert133

private lemma bellJoin34305_512 : bellRun 34305 512 (364471, 143039, 99471, 324777) = (325136, 187569, 188102, 129222) :=
  bellRun_join rfl rfl bellCert134 bellCert135

private lemma bellJoin34817_512 : bellRun 34817 512 (325136, 187569, 188102, 129222) = (353975, 233836, 88219, 77700) :=
  bellRun_join rfl rfl bellCert136 bellCert137

private lemma bellJoin35329_512 : bellRun 35329 512 (353975, 233836, 88219, 77700) = (239979, 273511, 25207, 220474) :=
  bellRun_join rfl rfl bellCert138 bellCert139

private lemma bellJoin35841_512 : bellRun 35841 512 (239979, 273511, 25207, 220474) = (287192, 219244, 360769, 181635) :=
  bellRun_join rfl rfl bellCert140 bellCert141

private lemma bellJoin36353_512 : bellRun 36353 512 (287192, 219244, 360769, 181635) = (248622, 49017, 127700, 103597) :=
  bellRun_join rfl rfl bellCert142 bellCert143

private lemma bellJoin36865_512 : bellRun 36865 512 (248622, 49017, 127700, 103597) = (131983, 235889, 312524, 114511) :=
  bellRun_join rfl rfl bellCert144 bellCert145

private lemma bellJoin37377_512 : bellRun 37377 512 (131983, 235889, 312524, 114511) = (210047, 16858, 98339, 365295) :=
  bellRun_join rfl rfl bellCert146 bellCert147

private lemma bellJoin37889_512 : bellRun 37889 512 (210047, 16858, 98339, 365295) = (335835, 300737, 124114, 220564) :=
  bellRun_join rfl rfl bellCert148 bellCert149

private lemma bellJoin38401_512 : bellRun 38401 512 (335835, 300737, 124114, 220564) = (331394, 130976, 286467, 134137) :=
  bellRun_join rfl rfl bellCert150 bellCert151

private lemma bellJoin38913_512 : bellRun 38913 512 (331394, 130976, 286467, 134137) = (87742, 350802, 255498, 217372) :=
  bellRun_join rfl rfl bellCert152 bellCert153

private lemma bellJoin39425_512 : bellRun 39425 512 (87742, 350802, 255498, 217372) = (45100, 47831, 193245, 96375) :=
  bellRun_join rfl rfl bellCert154 bellCert155

private lemma bellJoin39937_512 : bellRun 39937 512 (45100, 47831, 193245, 96375) = (65995, 5377, 315554, 186786) :=
  bellRun_join rfl rfl bellCert156 bellCert157

private lemma bellJoin40449_512 : bellRun 40449 512 (65995, 5377, 315554, 186786) = (209838, 222377, 90286, 34480) :=
  bellRun_join rfl rfl bellCert158 bellCert159

private lemma bellJoin40961_512 : bellRun 40961 512 (209838, 222377, 90286, 34480) = (69995, 108201, 218185, 106619) :=
  bellRun_join rfl rfl bellCert160 bellCert161

private lemma bellJoin41473_512 : bellRun 41473 512 (69995, 108201, 218185, 106619) = (222929, 73398, 148734, 2426) :=
  bellRun_join rfl rfl bellCert162 bellCert163

private lemma bellJoin41985_512 : bellRun 41985 512 (222929, 73398, 148734, 2426) = (93840, 155018, 41467, 161103) :=
  bellRun_join rfl rfl bellCert164 bellCert165

private lemma bellJoin42497_512 : bellRun 42497 512 (93840, 155018, 41467, 161103) = (214577, 270841, 331634, 280514) :=
  bellRun_join rfl rfl bellCert166 bellCert167

private lemma bellJoin43009_512 : bellRun 43009 512 (214577, 270841, 331634, 280514) = (15741, 47428, 65714, 255798) :=
  bellRun_join rfl rfl bellCert168 bellCert169

private lemma bellJoin43521_512 : bellRun 43521 512 (15741, 47428, 65714, 255798) = (322462, 271570, 357830, 330977) :=
  bellRun_join rfl rfl bellCert170 bellCert171

private lemma bellJoin44033_512 : bellRun 44033 512 (322462, 271570, 357830, 330977) = (56032, 5918, 75500, 206133) :=
  bellRun_join rfl rfl bellCert172 bellCert173

private lemma bellJoin44545_512 : bellRun 44545 512 (56032, 5918, 75500, 206133) = (320433, 77575, 214582, 174145) :=
  bellRun_join rfl rfl bellCert174 bellCert175

private lemma bellJoin45057_512 : bellRun 45057 512 (320433, 77575, 214582, 174145) = (188247, 61562, 329694, 128977) :=
  bellRun_join rfl rfl bellCert176 bellCert177

private lemma bellJoin45569_512 : bellRun 45569 512 (188247, 61562, 329694, 128977) = (2055, 71222, 85733, 238615) :=
  bellRun_join rfl rfl bellCert178 bellCert179

private lemma bellJoin46081_512 : bellRun 46081 512 (2055, 71222, 85733, 238615) = (270497, 30944, 40772, 57633) :=
  bellRun_join rfl rfl bellCert180 bellCert181

private lemma bellJoin46593_512 : bellRun 46593 512 (270497, 30944, 40772, 57633) = (46499, 291996, 210246, 189543) :=
  bellRun_join rfl rfl bellCert182 bellCert183

private lemma bellJoin47105_512 : bellRun 47105 512 (46499, 291996, 210246, 189543) = (16113, 226417, 87133, 212548) :=
  bellRun_join rfl rfl bellCert184 bellCert185

private lemma bellJoin47617_512 : bellRun 47617 512 (16113, 226417, 87133, 212548) = (146221, 98630, 70169, 27067) :=
  bellRun_join rfl rfl bellCert186 bellCert187

private lemma bellJoin48129_512 : bellRun 48129 512 (146221, 98630, 70169, 27067) = (362006, 41030, 139730, 287547) :=
  bellRun_join rfl rfl bellCert188 bellCert189

private lemma bellJoin48641_512 : bellRun 48641 512 (362006, 41030, 139730, 287547) = (302425, 98033, 172564, 57173) :=
  bellRun_join rfl rfl bellCert190 bellCert191

private lemma bellJoin49153_512 : bellRun 49153 512 (302425, 98033, 172564, 57173) = (172256, 352550, 343193, 306580) :=
  bellRun_join rfl rfl bellCert192 bellCert193

private lemma bellJoin49665_512 : bellRun 49665 512 (172256, 352550, 343193, 306580) = (35929, 116782, 238571, 10609) :=
  bellRun_join rfl rfl bellCert194 bellCert195

private lemma bellJoin50177_512 : bellRun 50177 512 (35929, 116782, 238571, 10609) = (22196, 22826, 68653, 44141) :=
  bellRun_join rfl rfl bellCert196 bellCert197

private lemma bellJoin50689_512 : bellRun 50689 512 (22196, 22826, 68653, 44141) = (263283, 12813, 66886, 191786) :=
  bellRun_join rfl rfl bellCert198 bellCert199

private lemma bellJoin51201_512 : bellRun 51201 512 (263283, 12813, 66886, 191786) = (102462, 111464, 150095, 227873) :=
  bellRun_join rfl rfl bellCert200 bellCert201

private lemma bellJoin51713_512 : bellRun 51713 512 (102462, 111464, 150095, 227873) = (160020, 163508, 65049, 72549) :=
  bellRun_join rfl rfl bellCert202 bellCert203

private lemma bellJoin52225_512 : bellRun 52225 512 (160020, 163508, 65049, 72549) = (1049, 283979, 89676, 24642) :=
  bellRun_join rfl rfl bellCert204 bellCert205

private lemma bellJoin52737_512 : bellRun 52737 512 (1049, 283979, 89676, 24642) = (5156, 194940, 8143, 119087) :=
  bellRun_join rfl rfl bellCert206 bellCert207

private lemma bellJoin53249_512 : bellRun 53249 512 (5156, 194940, 8143, 119087) = (291269, 199638, 39043, 225122) :=
  bellRun_join rfl rfl bellCert208 bellCert209

private lemma bellJoin53761_512 : bellRun 53761 512 (291269, 199638, 39043, 225122) = (180636, 46864, 49919, 322784) :=
  bellRun_join rfl rfl bellCert210 bellCert211

private lemma bellJoin54273_512 : bellRun 54273 512 (180636, 46864, 49919, 322784) = (196667, 323915, 88900, 299040) :=
  bellRun_join rfl rfl bellCert212 bellCert213

private lemma bellJoin54785_512 : bellRun 54785 512 (196667, 323915, 88900, 299040) = (337197, 148934, 356703, 158286) :=
  bellRun_join rfl rfl bellCert214 bellCert215

private lemma bellJoin55297_512 : bellRun 55297 512 (337197, 148934, 356703, 158286) = (209397, 213464, 339429, 117647) :=
  bellRun_join rfl rfl bellCert216 bellCert217

private lemma bellJoin55809_512 : bellRun 55809 512 (209397, 213464, 339429, 117647) = (188832, 81149, 122710, 178245) :=
  bellRun_join rfl rfl bellCert218 bellCert219

private lemma bellJoin56321_512 : bellRun 56321 512 (188832, 81149, 122710, 178245) = (4387, 44718, 65852, 140105) :=
  bellRun_join rfl rfl bellCert220 bellCert221

private lemma bellJoin56833_512 : bellRun 56833 512 (4387, 44718, 65852, 140105) = (84455, 287368, 113068, 119991) :=
  bellRun_join rfl rfl bellCert222 bellCert223

private lemma bellJoin57345_512 : bellRun 57345 512 (84455, 287368, 113068, 119991) = (300889, 319625, 295445, 182243) :=
  bellRun_join rfl rfl bellCert224 bellCert225

private lemma bellJoin57857_512 : bellRun 57857 512 (300889, 319625, 295445, 182243) = (358127, 167966, 166111, 57324) :=
  bellRun_join rfl rfl bellCert226 bellCert227

private lemma bellJoin58369_512 : bellRun 58369 512 (358127, 167966, 166111, 57324) = (227921, 11177, 208052, 216975) :=
  bellRun_join rfl rfl bellCert228 bellCert229

private lemma bellJoin58881_512 : bellRun 58881 512 (227921, 11177, 208052, 216975) = (11553, 72944, 25891, 331344) :=
  bellRun_join rfl rfl bellCert230 bellCert231

private lemma bellJoin59393_512 : bellRun 59393 512 (11553, 72944, 25891, 331344) = (263753, 193334, 29692, 155975) :=
  bellRun_join rfl rfl bellCert232 bellCert233

private lemma bellJoin59905_512 : bellRun 59905 512 (263753, 193334, 29692, 155975) = (22185, 72931, 122764, 200067) :=
  bellRun_join rfl rfl bellCert234 bellCert235

private lemma bellJoin60417_512 : bellRun 60417 512 (22185, 72931, 122764, 200067) = (352912, 11765, 151286, 11285) :=
  bellRun_join rfl rfl bellCert236 bellCert237

private lemma bellJoin60929_512 : bellRun 60929 512 (352912, 11765, 151286, 11285) = (243849, 244038, 167113, 326843) :=
  bellRun_join rfl rfl bellCert238 bellCert239

private lemma bellJoin61441_512 : bellRun 61441 512 (243849, 244038, 167113, 326843) = (233688, 175098, 266965, 277589) :=
  bellRun_join rfl rfl bellCert240 bellCert241

private lemma bellJoin61953_512 : bellRun 61953 512 (233688, 175098, 266965, 277589) = (124441, 295035, 296550, 1755) :=
  bellRun_join rfl rfl bellCert242 bellCert243

private lemma bellJoin1_1024 : bellRun 1 1024 (1, 212492, 159937, 0) = (206656, 34366, 54942, 303115) :=
  bellRun_join rfl rfl bellJoin1_512 bellJoin513_512

private lemma bellJoin1025_1024 : bellRun 1025 1024 (206656, 34366, 54942, 303115) = (97575, 215773, 322818, 157286) :=
  bellRun_join rfl rfl bellJoin1025_512 bellJoin1537_512

private lemma bellJoin2049_1024 : bellRun 2049 1024 (97575, 215773, 322818, 157286) = (89875, 212852, 263934, 103105) :=
  bellRun_join rfl rfl bellJoin2049_512 bellJoin2561_512

private lemma bellJoin3073_1024 : bellRun 3073 1024 (89875, 212852, 263934, 103105) = (88167, 126270, 114468, 50809) :=
  bellRun_join rfl rfl bellJoin3073_512 bellJoin3585_512

private lemma bellJoin4097_1024 : bellRun 4097 1024 (88167, 126270, 114468, 50809) = (20155, 146530, 164410, 91919) :=
  bellRun_join rfl rfl bellJoin4097_512 bellJoin4609_512

private lemma bellJoin5121_1024 : bellRun 5121 1024 (20155, 146530, 164410, 91919) = (252365, 345610, 221824, 54556) :=
  bellRun_join rfl rfl bellJoin5121_512 bellJoin5633_512

private lemma bellJoin6145_1024 : bellRun 6145 1024 (252365, 345610, 221824, 54556) = (223310, 317939, 322527, 335730) :=
  bellRun_join rfl rfl bellJoin6145_512 bellJoin6657_512

private lemma bellJoin7169_1024 : bellRun 7169 1024 (223310, 317939, 322527, 335730) = (107986, 158393, 111646, 261823) :=
  bellRun_join rfl rfl bellJoin7169_512 bellJoin7681_512

private lemma bellJoin8193_1024 : bellRun 8193 1024 (107986, 158393, 111646, 261823) = (163877, 250540, 156667, 350286) :=
  bellRun_join rfl rfl bellJoin8193_512 bellJoin8705_512

private lemma bellJoin9217_1024 : bellRun 9217 1024 (163877, 250540, 156667, 350286) = (2662, 174731, 354905, 357591) :=
  bellRun_join rfl rfl bellJoin9217_512 bellJoin9729_512

private lemma bellJoin10241_1024 : bellRun 10241 1024 (2662, 174731, 354905, 357591) = (316724, 217667, 296246, 233474) :=
  bellRun_join rfl rfl bellJoin10241_512 bellJoin10753_512

private lemma bellJoin11265_1024 : bellRun 11265 1024 (316724, 217667, 296246, 233474) = (335101, 46050, 17399, 148595) :=
  bellRun_join rfl rfl bellJoin11265_512 bellJoin11777_512

private lemma bellJoin12289_1024 : bellRun 12289 1024 (335101, 46050, 17399, 148595) = (28316, 127435, 192568, 188989) :=
  bellRun_join rfl rfl bellJoin12289_512 bellJoin12801_512

private lemma bellJoin13313_1024 : bellRun 13313 1024 (28316, 127435, 192568, 188989) = (249413, 317015, 177884, 201132) :=
  bellRun_join rfl rfl bellJoin13313_512 bellJoin13825_512

private lemma bellJoin14337_1024 : bellRun 14337 1024 (249413, 317015, 177884, 201132) = (248103, 357765, 8803, 145689) :=
  bellRun_join rfl rfl bellJoin14337_512 bellJoin14849_512

private lemma bellJoin15361_1024 : bellRun 15361 1024 (248103, 357765, 8803, 145689) = (347764, 144145, 270823, 322919) :=
  bellRun_join rfl rfl bellJoin15361_512 bellJoin15873_512

private lemma bellJoin16385_1024 : bellRun 16385 1024 (347764, 144145, 270823, 322919) = (77912, 25082, 183413, 365798) :=
  bellRun_join rfl rfl bellJoin16385_512 bellJoin16897_512

private lemma bellJoin17409_1024 : bellRun 17409 1024 (77912, 25082, 183413, 365798) = (252414, 168982, 105565, 4103) :=
  bellRun_join rfl rfl bellJoin17409_512 bellJoin17921_512

private lemma bellJoin18433_1024 : bellRun 18433 1024 (252414, 168982, 105565, 4103) = (145308, 70822, 117888, 107732) :=
  bellRun_join rfl rfl bellJoin18433_512 bellJoin18945_512

private lemma bellJoin19457_1024 : bellRun 19457 1024 (145308, 70822, 117888, 107732) = (158357, 245277, 158993, 181226) :=
  bellRun_join rfl rfl bellJoin19457_512 bellJoin19969_512

private lemma bellJoin20481_1024 : bellRun 20481 1024 (158357, 245277, 158993, 181226) = (107639, 161282, 85692, 103032) :=
  bellRun_join rfl rfl bellJoin20481_512 bellJoin20993_512

private lemma bellJoin21505_1024 : bellRun 21505 1024 (107639, 161282, 85692, 103032) = (61697, 318883, 53939, 38760) :=
  bellRun_join rfl rfl bellJoin21505_512 bellJoin22017_512

private lemma bellJoin22529_1024 : bellRun 22529 1024 (61697, 318883, 53939, 38760) = (278662, 251199, 105526, 37868) :=
  bellRun_join rfl rfl bellJoin22529_512 bellJoin23041_512

private lemma bellJoin23553_1024 : bellRun 23553 1024 (278662, 251199, 105526, 37868) = (338749, 62928, 121082, 100014) :=
  bellRun_join rfl rfl bellJoin23553_512 bellJoin24065_512

private lemma bellJoin24577_1024 : bellRun 24577 1024 (338749, 62928, 121082, 100014) = (144799, 101089, 361197, 74807) :=
  bellRun_join rfl rfl bellJoin24577_512 bellJoin25089_512

private lemma bellJoin25601_1024 : bellRun 25601 1024 (144799, 101089, 361197, 74807) = (57680, 345884, 2298, 229920) :=
  bellRun_join rfl rfl bellJoin25601_512 bellJoin26113_512

private lemma bellJoin26625_1024 : bellRun 26625 1024 (57680, 345884, 2298, 229920) = (39698, 212224, 280505, 249912) :=
  bellRun_join rfl rfl bellJoin26625_512 bellJoin27137_512

private lemma bellJoin27649_1024 : bellRun 27649 1024 (39698, 212224, 280505, 249912) = (280890, 169823, 284808, 323755) :=
  bellRun_join rfl rfl bellJoin27649_512 bellJoin28161_512

private lemma bellJoin28673_1024 : bellRun 28673 1024 (280890, 169823, 284808, 323755) = (138662, 274224, 234608, 70635) :=
  bellRun_join rfl rfl bellJoin28673_512 bellJoin29185_512

private lemma bellJoin29697_1024 : bellRun 29697 1024 (138662, 274224, 234608, 70635) = (333204, 150864, 25568, 302577) :=
  bellRun_join rfl rfl bellJoin29697_512 bellJoin30209_512

private lemma bellJoin30721_1024 : bellRun 30721 1024 (333204, 150864, 25568, 302577) = (6557, 203453, 302186, 191496) :=
  bellRun_join rfl rfl bellJoin30721_512 bellJoin31233_512

private lemma bellJoin31745_1024 : bellRun 31745 1024 (6557, 203453, 302186, 191496) = (297077, 4973, 342526, 222863) :=
  bellRun_join rfl rfl bellJoin31745_512 bellJoin32257_512

private lemma bellJoin32769_1024 : bellRun 32769 1024 (297077, 4973, 342526, 222863) = (352979, 316978, 258650, 289890) :=
  bellRun_join rfl rfl bellJoin32769_512 bellJoin33281_512

private lemma bellJoin33793_1024 : bellRun 33793 1024 (352979, 316978, 258650, 289890) = (325136, 187569, 188102, 129222) :=
  bellRun_join rfl rfl bellJoin33793_512 bellJoin34305_512

private lemma bellJoin34817_1024 : bellRun 34817 1024 (325136, 187569, 188102, 129222) = (239979, 273511, 25207, 220474) :=
  bellRun_join rfl rfl bellJoin34817_512 bellJoin35329_512

private lemma bellJoin35841_1024 : bellRun 35841 1024 (239979, 273511, 25207, 220474) = (248622, 49017, 127700, 103597) :=
  bellRun_join rfl rfl bellJoin35841_512 bellJoin36353_512

private lemma bellJoin36865_1024 : bellRun 36865 1024 (248622, 49017, 127700, 103597) = (210047, 16858, 98339, 365295) :=
  bellRun_join rfl rfl bellJoin36865_512 bellJoin37377_512

private lemma bellJoin37889_1024 : bellRun 37889 1024 (210047, 16858, 98339, 365295) = (331394, 130976, 286467, 134137) :=
  bellRun_join rfl rfl bellJoin37889_512 bellJoin38401_512

private lemma bellJoin38913_1024 : bellRun 38913 1024 (331394, 130976, 286467, 134137) = (45100, 47831, 193245, 96375) :=
  bellRun_join rfl rfl bellJoin38913_512 bellJoin39425_512

private lemma bellJoin39937_1024 : bellRun 39937 1024 (45100, 47831, 193245, 96375) = (209838, 222377, 90286, 34480) :=
  bellRun_join rfl rfl bellJoin39937_512 bellJoin40449_512

private lemma bellJoin40961_1024 : bellRun 40961 1024 (209838, 222377, 90286, 34480) = (222929, 73398, 148734, 2426) :=
  bellRun_join rfl rfl bellJoin40961_512 bellJoin41473_512

private lemma bellJoin41985_1024 : bellRun 41985 1024 (222929, 73398, 148734, 2426) = (214577, 270841, 331634, 280514) :=
  bellRun_join rfl rfl bellJoin41985_512 bellJoin42497_512

private lemma bellJoin43009_1024 : bellRun 43009 1024 (214577, 270841, 331634, 280514) = (322462, 271570, 357830, 330977) :=
  bellRun_join rfl rfl bellJoin43009_512 bellJoin43521_512

private lemma bellJoin44033_1024 : bellRun 44033 1024 (322462, 271570, 357830, 330977) = (320433, 77575, 214582, 174145) :=
  bellRun_join rfl rfl bellJoin44033_512 bellJoin44545_512

private lemma bellJoin45057_1024 : bellRun 45057 1024 (320433, 77575, 214582, 174145) = (2055, 71222, 85733, 238615) :=
  bellRun_join rfl rfl bellJoin45057_512 bellJoin45569_512

private lemma bellJoin46081_1024 : bellRun 46081 1024 (2055, 71222, 85733, 238615) = (46499, 291996, 210246, 189543) :=
  bellRun_join rfl rfl bellJoin46081_512 bellJoin46593_512

private lemma bellJoin47105_1024 : bellRun 47105 1024 (46499, 291996, 210246, 189543) = (146221, 98630, 70169, 27067) :=
  bellRun_join rfl rfl bellJoin47105_512 bellJoin47617_512

private lemma bellJoin48129_1024 : bellRun 48129 1024 (146221, 98630, 70169, 27067) = (302425, 98033, 172564, 57173) :=
  bellRun_join rfl rfl bellJoin48129_512 bellJoin48641_512

private lemma bellJoin49153_1024 : bellRun 49153 1024 (302425, 98033, 172564, 57173) = (35929, 116782, 238571, 10609) :=
  bellRun_join rfl rfl bellJoin49153_512 bellJoin49665_512

private lemma bellJoin50177_1024 : bellRun 50177 1024 (35929, 116782, 238571, 10609) = (263283, 12813, 66886, 191786) :=
  bellRun_join rfl rfl bellJoin50177_512 bellJoin50689_512

private lemma bellJoin51201_1024 : bellRun 51201 1024 (263283, 12813, 66886, 191786) = (160020, 163508, 65049, 72549) :=
  bellRun_join rfl rfl bellJoin51201_512 bellJoin51713_512

private lemma bellJoin52225_1024 : bellRun 52225 1024 (160020, 163508, 65049, 72549) = (5156, 194940, 8143, 119087) :=
  bellRun_join rfl rfl bellJoin52225_512 bellJoin52737_512

private lemma bellJoin53249_1024 : bellRun 53249 1024 (5156, 194940, 8143, 119087) = (180636, 46864, 49919, 322784) :=
  bellRun_join rfl rfl bellJoin53249_512 bellJoin53761_512

private lemma bellJoin54273_1024 : bellRun 54273 1024 (180636, 46864, 49919, 322784) = (337197, 148934, 356703, 158286) :=
  bellRun_join rfl rfl bellJoin54273_512 bellJoin54785_512

private lemma bellJoin55297_1024 : bellRun 55297 1024 (337197, 148934, 356703, 158286) = (188832, 81149, 122710, 178245) :=
  bellRun_join rfl rfl bellJoin55297_512 bellJoin55809_512

private lemma bellJoin56321_1024 : bellRun 56321 1024 (188832, 81149, 122710, 178245) = (84455, 287368, 113068, 119991) :=
  bellRun_join rfl rfl bellJoin56321_512 bellJoin56833_512

private lemma bellJoin57345_1024 : bellRun 57345 1024 (84455, 287368, 113068, 119991) = (358127, 167966, 166111, 57324) :=
  bellRun_join rfl rfl bellJoin57345_512 bellJoin57857_512

private lemma bellJoin58369_1024 : bellRun 58369 1024 (358127, 167966, 166111, 57324) = (11553, 72944, 25891, 331344) :=
  bellRun_join rfl rfl bellJoin58369_512 bellJoin58881_512

private lemma bellJoin59393_1024 : bellRun 59393 1024 (11553, 72944, 25891, 331344) = (22185, 72931, 122764, 200067) :=
  bellRun_join rfl rfl bellJoin59393_512 bellJoin59905_512

private lemma bellJoin60417_1024 : bellRun 60417 1024 (22185, 72931, 122764, 200067) = (243849, 244038, 167113, 326843) :=
  bellRun_join rfl rfl bellJoin60417_512 bellJoin60929_512

private lemma bellJoin61441_1024 : bellRun 61441 1024 (243849, 244038, 167113, 326843) = (124441, 295035, 296550, 1755) :=
  bellRun_join rfl rfl bellJoin61441_512 bellJoin61953_512

private lemma bellJoin1_2048 : bellRun 1 2048 (1, 212492, 159937, 0) = (97575, 215773, 322818, 157286) :=
  bellRun_join rfl rfl bellJoin1_1024 bellJoin1025_1024

private lemma bellJoin2049_2048 : bellRun 2049 2048 (97575, 215773, 322818, 157286) = (88167, 126270, 114468, 50809) :=
  bellRun_join rfl rfl bellJoin2049_1024 bellJoin3073_1024

private lemma bellJoin4097_2048 : bellRun 4097 2048 (88167, 126270, 114468, 50809) = (252365, 345610, 221824, 54556) :=
  bellRun_join rfl rfl bellJoin4097_1024 bellJoin5121_1024

private lemma bellJoin6145_2048 : bellRun 6145 2048 (252365, 345610, 221824, 54556) = (107986, 158393, 111646, 261823) :=
  bellRun_join rfl rfl bellJoin6145_1024 bellJoin7169_1024

private lemma bellJoin8193_2048 : bellRun 8193 2048 (107986, 158393, 111646, 261823) = (2662, 174731, 354905, 357591) :=
  bellRun_join rfl rfl bellJoin8193_1024 bellJoin9217_1024

private lemma bellJoin10241_2048 : bellRun 10241 2048 (2662, 174731, 354905, 357591) = (335101, 46050, 17399, 148595) :=
  bellRun_join rfl rfl bellJoin10241_1024 bellJoin11265_1024

private lemma bellJoin12289_2048 : bellRun 12289 2048 (335101, 46050, 17399, 148595) = (249413, 317015, 177884, 201132) :=
  bellRun_join rfl rfl bellJoin12289_1024 bellJoin13313_1024

private lemma bellJoin14337_2048 : bellRun 14337 2048 (249413, 317015, 177884, 201132) = (347764, 144145, 270823, 322919) :=
  bellRun_join rfl rfl bellJoin14337_1024 bellJoin15361_1024

private lemma bellJoin16385_2048 : bellRun 16385 2048 (347764, 144145, 270823, 322919) = (252414, 168982, 105565, 4103) :=
  bellRun_join rfl rfl bellJoin16385_1024 bellJoin17409_1024

private lemma bellJoin18433_2048 : bellRun 18433 2048 (252414, 168982, 105565, 4103) = (158357, 245277, 158993, 181226) :=
  bellRun_join rfl rfl bellJoin18433_1024 bellJoin19457_1024

private lemma bellJoin20481_2048 : bellRun 20481 2048 (158357, 245277, 158993, 181226) = (61697, 318883, 53939, 38760) :=
  bellRun_join rfl rfl bellJoin20481_1024 bellJoin21505_1024

private lemma bellJoin22529_2048 : bellRun 22529 2048 (61697, 318883, 53939, 38760) = (338749, 62928, 121082, 100014) :=
  bellRun_join rfl rfl bellJoin22529_1024 bellJoin23553_1024

private lemma bellJoin24577_2048 : bellRun 24577 2048 (338749, 62928, 121082, 100014) = (57680, 345884, 2298, 229920) :=
  bellRun_join rfl rfl bellJoin24577_1024 bellJoin25601_1024

private lemma bellJoin26625_2048 : bellRun 26625 2048 (57680, 345884, 2298, 229920) = (280890, 169823, 284808, 323755) :=
  bellRun_join rfl rfl bellJoin26625_1024 bellJoin27649_1024

private lemma bellJoin28673_2048 : bellRun 28673 2048 (280890, 169823, 284808, 323755) = (333204, 150864, 25568, 302577) :=
  bellRun_join rfl rfl bellJoin28673_1024 bellJoin29697_1024

private lemma bellJoin30721_2048 : bellRun 30721 2048 (333204, 150864, 25568, 302577) = (297077, 4973, 342526, 222863) :=
  bellRun_join rfl rfl bellJoin30721_1024 bellJoin31745_1024

private lemma bellJoin32769_2048 : bellRun 32769 2048 (297077, 4973, 342526, 222863) = (325136, 187569, 188102, 129222) :=
  bellRun_join rfl rfl bellJoin32769_1024 bellJoin33793_1024

private lemma bellJoin34817_2048 : bellRun 34817 2048 (325136, 187569, 188102, 129222) = (248622, 49017, 127700, 103597) :=
  bellRun_join rfl rfl bellJoin34817_1024 bellJoin35841_1024

private lemma bellJoin36865_2048 : bellRun 36865 2048 (248622, 49017, 127700, 103597) = (331394, 130976, 286467, 134137) :=
  bellRun_join rfl rfl bellJoin36865_1024 bellJoin37889_1024

private lemma bellJoin38913_2048 : bellRun 38913 2048 (331394, 130976, 286467, 134137) = (209838, 222377, 90286, 34480) :=
  bellRun_join rfl rfl bellJoin38913_1024 bellJoin39937_1024

private lemma bellJoin40961_2048 : bellRun 40961 2048 (209838, 222377, 90286, 34480) = (214577, 270841, 331634, 280514) :=
  bellRun_join rfl rfl bellJoin40961_1024 bellJoin41985_1024

private lemma bellJoin43009_2048 : bellRun 43009 2048 (214577, 270841, 331634, 280514) = (320433, 77575, 214582, 174145) :=
  bellRun_join rfl rfl bellJoin43009_1024 bellJoin44033_1024

private lemma bellJoin45057_2048 : bellRun 45057 2048 (320433, 77575, 214582, 174145) = (46499, 291996, 210246, 189543) :=
  bellRun_join rfl rfl bellJoin45057_1024 bellJoin46081_1024

private lemma bellJoin47105_2048 : bellRun 47105 2048 (46499, 291996, 210246, 189543) = (302425, 98033, 172564, 57173) :=
  bellRun_join rfl rfl bellJoin47105_1024 bellJoin48129_1024

private lemma bellJoin49153_2048 : bellRun 49153 2048 (302425, 98033, 172564, 57173) = (263283, 12813, 66886, 191786) :=
  bellRun_join rfl rfl bellJoin49153_1024 bellJoin50177_1024

private lemma bellJoin51201_2048 : bellRun 51201 2048 (263283, 12813, 66886, 191786) = (5156, 194940, 8143, 119087) :=
  bellRun_join rfl rfl bellJoin51201_1024 bellJoin52225_1024

private lemma bellJoin53249_2048 : bellRun 53249 2048 (5156, 194940, 8143, 119087) = (337197, 148934, 356703, 158286) :=
  bellRun_join rfl rfl bellJoin53249_1024 bellJoin54273_1024

private lemma bellJoin55297_2048 : bellRun 55297 2048 (337197, 148934, 356703, 158286) = (84455, 287368, 113068, 119991) :=
  bellRun_join rfl rfl bellJoin55297_1024 bellJoin56321_1024

private lemma bellJoin57345_2048 : bellRun 57345 2048 (84455, 287368, 113068, 119991) = (11553, 72944, 25891, 331344) :=
  bellRun_join rfl rfl bellJoin57345_1024 bellJoin58369_1024

private lemma bellJoin59393_2048 : bellRun 59393 2048 (11553, 72944, 25891, 331344) = (243849, 244038, 167113, 326843) :=
  bellRun_join rfl rfl bellJoin59393_1024 bellJoin60417_1024

private lemma bellJoin61441_1260 : bellRun 61441 1260 (243849, 244038, 167113, 326843) = (51661, 1, 1, 0) :=
  bellRun_join rfl rfl bellJoin61441_1024 bellCert244

private lemma bellJoin1_4096 : bellRun 1 4096 (1, 212492, 159937, 0) = (88167, 126270, 114468, 50809) :=
  bellRun_join rfl rfl bellJoin1_2048 bellJoin2049_2048

private lemma bellJoin4097_4096 : bellRun 4097 4096 (88167, 126270, 114468, 50809) = (107986, 158393, 111646, 261823) :=
  bellRun_join rfl rfl bellJoin4097_2048 bellJoin6145_2048

private lemma bellJoin8193_4096 : bellRun 8193 4096 (107986, 158393, 111646, 261823) = (335101, 46050, 17399, 148595) :=
  bellRun_join rfl rfl bellJoin8193_2048 bellJoin10241_2048

private lemma bellJoin12289_4096 : bellRun 12289 4096 (335101, 46050, 17399, 148595) = (347764, 144145, 270823, 322919) :=
  bellRun_join rfl rfl bellJoin12289_2048 bellJoin14337_2048

private lemma bellJoin16385_4096 : bellRun 16385 4096 (347764, 144145, 270823, 322919) = (158357, 245277, 158993, 181226) :=
  bellRun_join rfl rfl bellJoin16385_2048 bellJoin18433_2048

private lemma bellJoin20481_4096 : bellRun 20481 4096 (158357, 245277, 158993, 181226) = (338749, 62928, 121082, 100014) :=
  bellRun_join rfl rfl bellJoin20481_2048 bellJoin22529_2048

private lemma bellJoin24577_4096 : bellRun 24577 4096 (338749, 62928, 121082, 100014) = (280890, 169823, 284808, 323755) :=
  bellRun_join rfl rfl bellJoin24577_2048 bellJoin26625_2048

private lemma bellJoin28673_4096 : bellRun 28673 4096 (280890, 169823, 284808, 323755) = (297077, 4973, 342526, 222863) :=
  bellRun_join rfl rfl bellJoin28673_2048 bellJoin30721_2048

private lemma bellJoin32769_4096 : bellRun 32769 4096 (297077, 4973, 342526, 222863) = (248622, 49017, 127700, 103597) :=
  bellRun_join rfl rfl bellJoin32769_2048 bellJoin34817_2048

private lemma bellJoin36865_4096 : bellRun 36865 4096 (248622, 49017, 127700, 103597) = (209838, 222377, 90286, 34480) :=
  bellRun_join rfl rfl bellJoin36865_2048 bellJoin38913_2048

private lemma bellJoin40961_4096 : bellRun 40961 4096 (209838, 222377, 90286, 34480) = (320433, 77575, 214582, 174145) :=
  bellRun_join rfl rfl bellJoin40961_2048 bellJoin43009_2048

private lemma bellJoin45057_4096 : bellRun 45057 4096 (320433, 77575, 214582, 174145) = (302425, 98033, 172564, 57173) :=
  bellRun_join rfl rfl bellJoin45057_2048 bellJoin47105_2048

private lemma bellJoin49153_4096 : bellRun 49153 4096 (302425, 98033, 172564, 57173) = (5156, 194940, 8143, 119087) :=
  bellRun_join rfl rfl bellJoin49153_2048 bellJoin51201_2048

private lemma bellJoin53249_4096 : bellRun 53249 4096 (5156, 194940, 8143, 119087) = (84455, 287368, 113068, 119991) :=
  bellRun_join rfl rfl bellJoin53249_2048 bellJoin55297_2048

private lemma bellJoin57345_4096 : bellRun 57345 4096 (84455, 287368, 113068, 119991) = (243849, 244038, 167113, 326843) :=
  bellRun_join rfl rfl bellJoin57345_2048 bellJoin59393_2048

private lemma bellJoin1_8192 : bellRun 1 8192 (1, 212492, 159937, 0) = (107986, 158393, 111646, 261823) :=
  bellRun_join rfl rfl bellJoin1_4096 bellJoin4097_4096

private lemma bellJoin8193_8192 : bellRun 8193 8192 (107986, 158393, 111646, 261823) = (347764, 144145, 270823, 322919) :=
  bellRun_join rfl rfl bellJoin8193_4096 bellJoin12289_4096

private lemma bellJoin16385_8192 : bellRun 16385 8192 (347764, 144145, 270823, 322919) = (338749, 62928, 121082, 100014) :=
  bellRun_join rfl rfl bellJoin16385_4096 bellJoin20481_4096

private lemma bellJoin24577_8192 : bellRun 24577 8192 (338749, 62928, 121082, 100014) = (297077, 4973, 342526, 222863) :=
  bellRun_join rfl rfl bellJoin24577_4096 bellJoin28673_4096

private lemma bellJoin32769_8192 : bellRun 32769 8192 (297077, 4973, 342526, 222863) = (209838, 222377, 90286, 34480) :=
  bellRun_join rfl rfl bellJoin32769_4096 bellJoin36865_4096

private lemma bellJoin40961_8192 : bellRun 40961 8192 (209838, 222377, 90286, 34480) = (302425, 98033, 172564, 57173) :=
  bellRun_join rfl rfl bellJoin40961_4096 bellJoin45057_4096

private lemma bellJoin49153_8192 : bellRun 49153 8192 (302425, 98033, 172564, 57173) = (84455, 287368, 113068, 119991) :=
  bellRun_join rfl rfl bellJoin49153_4096 bellJoin53249_4096

private lemma bellJoin57345_5356 : bellRun 57345 5356 (84455, 287368, 113068, 119991) = (51661, 1, 1, 0) :=
  bellRun_join rfl rfl bellJoin57345_4096 bellJoin61441_1260

private lemma bellJoin1_16384 : bellRun 1 16384 (1, 212492, 159937, 0) = (347764, 144145, 270823, 322919) :=
  bellRun_join rfl rfl bellJoin1_8192 bellJoin8193_8192

private lemma bellJoin16385_16384 : bellRun 16385 16384 (347764, 144145, 270823, 322919) = (297077, 4973, 342526, 222863) :=
  bellRun_join rfl rfl bellJoin16385_8192 bellJoin24577_8192

private lemma bellJoin32769_16384 : bellRun 32769 16384 (297077, 4973, 342526, 222863) = (302425, 98033, 172564, 57173) :=
  bellRun_join rfl rfl bellJoin32769_8192 bellJoin40961_8192

private lemma bellJoin49153_13548 : bellRun 49153 13548 (302425, 98033, 172564, 57173) = (51661, 1, 1, 0) :=
  bellRun_join rfl rfl bellJoin49153_8192 bellJoin57345_5356

private lemma bellJoin1_32768 : bellRun 1 32768 (1, 212492, 159937, 0) = (297077, 4973, 342526, 222863) :=
  bellRun_join rfl rfl bellJoin1_16384 bellJoin16385_16384

private lemma bellJoin32769_29932 : bellRun 32769 29932 (297077, 4973, 342526, 222863) = (51661, 1, 1, 0) :=
  bellRun_join rfl rfl bellJoin32769_16384 bellJoin49153_13548

private lemma bellJoin1_62700 : bellRun 1 62700 (1, 212492, 159937, 0) = (51661, 1, 1, 0) :=
  bellRun_join rfl rfl bellJoin1_32768 bellJoin32769_29932


private lemma bellWitness : p ∣ OMA.S_oeis_a245595.bell m := by
  apply (ZMod.natCast_eq_zero_iff _ _).1
  rw [cast_bell_eq_sum m fact_ne]
  change (∑ j ∈ range (m + 1), term j) = 0
  rw [sum_range_succ']
  have hz : term 0 = 0 := by
    unfold term
    rw [Nat.cast_zero, zero_pow (by decide), zero_mul, zero_mul]
  rw [hz]
  simp only [add_zero]
  have hf : (m.factorial : R) = 51661 := by
    have h := facRun_correct 1 m (by decide)
    change facRun 1 m 1 = (m.factorial : R) at h
    exact h.symm.trans facJoin1_62700
  have hi : (invFact m : R) = 212492 := by
    unfold invFact
    rw [hf, ← invPow_eq _ (by decide)]
    decide +kernel
  have hs : (alternatingInvFact m : R) = 159937 := by
    have h := congrArg Prod.snd (prepRun_correct m m le_rfl le_rfl 1)
    have h0 : (alternatingInvFact 0 : R) = 1 := by simp [alternatingInvFact, invFact]
    rw [hi, prepJoin62700_62700] at h
    simp only [Nat.sub_self, h0] at h
    rw [add_comm (1 : R), add_sub_cancel_right] at h
    exact h.symm
  have h := bellRun_correct 1 m (by decide) (by decide) 0
  have hf0 : ((1 - 1).factorial : R) = 1 := by decide
  rw [hf0, Nat.add_sub_cancel, hi, hs, bellJoin1_62700] at h
  have ht := congrArg (fun x : R × R × R × R ↦ x.2.2.2) h
  change 0 = 0 + ∑ i ∈ range m, term (1 + i) at ht
  simpa only [zero_add, Nat.add_comm 1] using ht.symm

end Proof_S_oeis_a245595

open Proof_S_oeis_a245595

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245595.main) := by
  intro h
  have hp := Nat.nth_count primeP
  rw [computedPrimeIndex] at hp
  exact h 31350 (by decide) (hp.symm ▸ bellWitness)
