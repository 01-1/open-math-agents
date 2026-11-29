import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4
import Mathlib

open Finset

/-
Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R4.H2

Statement. There is L > 0 such that every nonempty A in [1, n] whose midpoint-incidence
quotient q = max(2, T / |A|) (T = ordered pairs of A with midpoint in A, diagonal included) is
at most 2 ^ (alpha * Lambda ^ 2), Lambda = log_2 (n / r_3(n)), has
|A| <= L * n * (r_3(n) / n) ^ (1 - 2 * sqrt (2 * alpha)).

Mathematics. This is a consequence of: every finite nonempty set A of natural numbers has a
subset B without three-term progressions, |B| >= c |A| / 2 ^ (2 sqrt (2 log_2 q))
(`zz` below). That is Proposition 6.7 of C. Pohoata and O. Roche-Newton, Four-term
progression free sets with three-term progressions in all large subsets (arXiv:1905.08457),
without its (log q)^(1/4) gain. Their proof is the argument of B. Green and J. Wolf, A note on
Elkin's improvement of Behrend's construction (arXiv:0810.0732), after M. Elkin (2011) and
F. Behrend (1946): a thin annulus, the parallelogram law, zv of one point of every
progression, and a random affine map. Both texts were read (statement and proof) before this
file was planned. For A = [1, n] the step needs Behrend's bound without the classical
(log n)^(1/4) loss, which Mathlib's Behrend.roth_lower_bound does not give, so the construction
is redone here in a discrete form:
  Part B (zm, zf, zg, zs, zt, xd, zh,
    zc): in the box [0, 2^m)^k cut into annuli of width k / 64 + 1 in the squared
    norm, a progression inside one annulus has a short step y and its first point lies in a
    thin slab orthogonal to y; counting gives an annulus with few such points, they are deleted,
    and Mathlib's digit map Behrend.map carries the rest into the natural numbers.
  Part S (xi, zk, zv, za): a progression-free S in [0, M) is
    blown up to a subset of ZMod P with few progressions and pulled back to A along an affine
    map x -> a x + b chosen by averaging; one point of every remaining progression is deleted.
  Part F (xj, xk, zz, zl, xr, main): the choice k ~ sqrt (2 log_2 q),
    m ~ k / 2, and the passage to the extremal number r 3 n of the project through
    free_of_noAP and card_le_maxCard of the merged reductions R2.H1.R1 and R2.
This is a formalization of known mathematics by an elementary discrete variant of the cited
proofs; it is not a new result and not a transcription of an existing Lean development.

How the file was made. A lead agent (Claude) wrote a blueprint of fifteen lemma statements,
tested each by exact brute force on small cases, proved the target from them, and handed the
lemmas to parallel worker agents (Claude); the pieces were assembled mechanically and the whole
file was compiled behind the text of the pending reduction.

Strongest objection met, and its answer. The objection: the reduction describes this step as a
finite analytic estimate, so a short proof from Mathlib's Behrend bound should exist and the
long construction would be wasted. Answer: no. Taking A = [1, n] (q is about n / 2) and
alpha = log_2 (n / 2) / Lambda ^ 2 in the statement gives
r_3(n) >= n / (L * 2 ^ (2 sqrt (2 log_2 (n / 2)))), Behrend's bound with the sharp constant
2 sqrt 2 and no logarithmic loss; Mathlib has exp (-4 sqrt (log n)), i.e. the constant
4 / sqrt (log 2) = 4.80 in place of 2 sqrt 2 = 2.83. Second objection: the constant L must not
depend on alpha. Answer: L = 1 / c with c from `zz`, which is absolute; alpha enters only
through sqrt (2 log_2 q) <= sqrt (2 alpha) * Lambda (and Lambda >= 0 because r_3(n) <= n).
-/

namespace OMA.BehrendRel

/-- Ordered pairs of distinct elements of `A` whose midpoint lies in `A`. -/
def xu (A : Finset ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ ∃ w ∈ A, p.1 + p.2 = 2 * w)).card

/-- Pairs `(s, t)`, `t ≠ 0`, with `s, s + t, s + 2 t` all in `S` (a subset of `ZMod P`). -/
def xv {P : ℕ} [NeZero P] (S : Finset (ZMod P)) : ℕ :=
  ((S ×ˢ (univ : Finset (ZMod P))).filter
    (fun p : ZMod P × ZMod P => p.2 ≠ 0 ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card

/-- The squared Euclidean norm of a lattice point. -/
def xs {k : ℕ} (x : Fin k → ℕ) : ℕ := ∑ i, x i ^ 2

/-- Points `a` of the box `[0, d)^k` that are the first point of a nontrivial three-term
progression `a, b, c` of the box lying in one annulus `{x : xs x / w = j}`. -/
def xt (k d w : ℕ) : Finset (Fin k → ℕ) :=
  (Behrend.box k d).filter (fun a => ∃ b ∈ Behrend.box k d, ∃ c ∈ Behrend.box k d,
    a ≠ b ∧ a + c = b + b ∧ xs a / w = xs b / w ∧ xs c / w = xs b / w)

-- zm
section VC

open Finset

lemma xa (w : ℕ) :
    ∑ t ∈ Icc (-(w : ℤ)) (w : ℤ), ((1:ℝ)/16) ^ (t.natAbs ^ 2)
      ≤ 17/15 - 2/15 * ((1:ℝ)/16) ^ w := by
  induction w with
  | zero => norm_num
  | succ n ih =>
    have hset : Icc (-((n+1 : ℕ) : ℤ)) ((n+1 : ℕ) : ℤ)
        = insert (-((n:ℤ)+1)) (insert ((n:ℤ)+1) (Icc (-(n:ℤ)) (n:ℤ))) := by
      ext t
      simp only [mem_insert, mem_Icc]
      push_cast
      omega
    rw [hset, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega)]
    have h1 : ((-((n:ℤ)+1)).natAbs) = n+1 := by omega
    have h2 : (((n:ℤ)+1)).natAbs = n+1 := by omega
    rw [h1, h2]
    have hx : ((1:ℝ)/16) ^ ((n+1)^2) ≤ ((1:ℝ)/16)^(n+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    have h3 : ((1:ℝ)/16)^(n+1) = ((1:ℝ)/16)^n * (1/16) := pow_succ _ _
    linarith

lemma zr (w : ℕ) :
    ∑ t ∈ Icc (-(w : ℤ)) (w : ℤ), ((1:ℝ)/16) ^ (t.natAbs ^ 2) ≤ 17/15 := by
  have := xa w
  have : (0:ℝ) ≤ ((1:ℝ)/16) ^ w := by positivity
  linarith

lemma zm (k w : ℕ) :
    ((Fintype.piFinset fun _ : Fin k => Icc (-(w : ℤ)) (w : ℤ)).filter
      (fun y : Fin k → ℤ => ∑ i, y i ^ 2 < (w : ℤ))).card * 15 ^ k ≤ 16 ^ w * 17 ^ k := by
  set F := ((Fintype.piFinset fun _ : Fin k => Icc (-(w : ℤ)) (w : ℤ)).filter
      (fun y : Fin k → ℤ => ∑ i, y i ^ 2 < (w : ℤ))) with hF
  have key : (F.card : ℝ) ≤ 16 ^ w * (17/15 : ℝ) ^ k := by
    calc (F.card : ℝ) = ∑ y ∈ F, (1:ℝ) := by simp
    _ ≤ ∑ y ∈ F, (16:ℝ)^w * ∏ i, ((1:ℝ)/16) ^ ((y i).natAbs ^ 2) := by
        apply sum_le_sum
        intro y hy
        rw [hF, mem_filter] at hy
        rw [prod_pow_eq_pow_sum]
        have hlt : ∑ i, (y i).natAbs ^ 2 < w := by
          have h : ((∑ i, (y i).natAbs ^ 2 : ℕ) : ℤ) = ∑ i, y i ^ 2 := by
            push_cast
            simp
          omega
        have h1 : ((1:ℝ)/16) ^ w ≤ ((1:ℝ)/16) ^ (∑ i, (y i).natAbs ^ 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
        have h16 : (16:ℝ)^w * ((1:ℝ)/16)^w = 1 := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 16) w]
    _ ≤ ∑ y ∈ (Fintype.piFinset fun _ : Fin k => Icc (-(w : ℤ)) (w : ℤ)),
          (16:ℝ)^w * ∏ i, ((1:ℝ)/16) ^ ((y i).natAbs ^ 2) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = 16^w * (∑ t ∈ Icc (-(w : ℤ)) (w : ℤ), ((1:ℝ)/16) ^ (t.natAbs ^ 2))^k := by
        rw [← mul_sum, sum_pow']
    _ ≤ 16^w * (17/15 : ℝ)^k := by
        gcongr
        exact zr w
  have hfin : ((F.card * 15 ^ k : ℕ) : ℝ) ≤ ((16 ^ w * 17 ^ k : ℕ) : ℝ) := by
    push_cast
    have h15 : (0:ℝ) ≤ 15 ^ k := by positivity
    calc (F.card : ℝ) * 15 ^ k ≤ 16 ^ w * (17/15 : ℝ) ^ k * 15 ^ k :=
          mul_le_mul_of_nonneg_right key h15
    _ = 16 ^ w * 17 ^ k := by
          rw [div_pow, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast hfin

end VC

-- zf
section SL

open Finset

/-- Splitting off the coordinate `i₀` of the inner product. -/
lemma zd {k : ℕ} (y : Fin k → ℤ) (i₀ : Fin k) (a : Fin k → ℕ) :
    ∑ i, (a i : ℤ) * y i
      = (a i₀ : ℤ) * y i₀ + ∑ i, ((Function.update a i₀ 0 i : ℕ) : ℤ) * y i := by
  have h : ∀ i, (a i : ℤ) * y i
      = (if i = i₀ then (a i₀ : ℤ) * y i₀ else 0)
        + ((Function.update a i₀ 0 i : ℕ) : ℤ) * y i := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  rw [sum_congr rfl (fun i _ => h i), sum_add_distrib, sum_ite_eq']
  simp

/-- The box with the coordinate `i₀` frozen at `0` has `d^(k-1)` points. -/
lemma zb (k d : ℕ) (i₀ : Fin k) :
    (Fintype.piFinset (Function.update (fun _ : Fin k => range d) i₀ {0})).card
      = d ^ (k - 1) := by
  rw [Fintype.card_piFinset]
  have h : ∀ i, (Function.update (fun _ : Fin k => range d) i₀ {0} i).card
      = Function.update (fun _ : Fin k => d) i₀ 1 i := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  rw [prod_congr rfl (fun i _ => h i), prod_update_of_mem (mem_univ i₀)]
  simp [card_sdiff]

lemma zf (k d w : ℕ) (y : Fin k → ℤ) (hy : y ≠ 0) :
    ((Behrend.box k d).filter (fun a : Fin k → ℕ =>
      |2 * ∑ i, (a i : ℤ) * y i + ∑ i, y i ^ 2| < (w : ℤ))).card ≤ w * d ^ (k - 1) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, y i₀ ≠ 0 := by
    by_contra hcon
    exact hy (funext fun i => by
      by_contra h
      exact hcon ⟨i, h⟩)
  have hcard : ((Ioc (0 : ℤ) (w : ℤ)) ×ˢ
      (Fintype.piFinset (Function.update (fun _ : Fin k => range d) i₀ {0}))).card
        = w * d ^ (k - 1) := by
    rw [card_product, zb, Int.card_Ioc]
    simp
  rw [← hcard]
  refine card_le_card_of_injOn
    (fun a : Fin k → ℕ =>
      ((a i₀ : ℤ) * y i₀
          - (-(w : ℤ) - (2 * ∑ i, ((Function.update a i₀ 0 i : ℕ) : ℤ) * y i + ∑ i, y i ^ 2)) / 2,
        Function.update a i₀ 0)) ?_ ?_
  · intro a ha
    rw [mem_coe, mem_filter, Behrend.mem_box] at ha
    obtain ⟨hbox, hslab⟩ := ha
    rw [zd y i₀ a, abs_lt] at hslab
    rw [mem_coe, mem_product]
    refine ⟨?_, ?_⟩
    · rw [mem_Ioc]
      dsimp only
      generalize (a i₀ : ℤ) * y i₀ = t at hslab ⊢
      generalize (∑ i, ((Function.update a i₀ 0 i : ℕ) : ℤ) * y i) = u at hslab ⊢
      generalize (∑ i, y i ^ 2) = v at hslab ⊢
      omega
    · rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i = i₀
      · subst hi; simp
      · simpa [hi] using hbox i
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    rw [h2] at h1
    have h3 : (a i₀ : ℤ) * y i₀ = (b i₀ : ℤ) * y i₀ := by linarith
    have h4 : a i₀ = b i₀ := by exact_mod_cast mul_right_cancel₀ hi₀ h3
    funext i
    by_cases hi : i = i₀
    · subst hi; exact h4
    · have := congrFun h2 i
      simpa [hi] using this

end SL

-- zg
section AN

lemma zn (w A B C j : ℕ) (S T : ℤ) (hw : 0 < w)
    (hA : A / w = j) (hB : B / w = j) (hC : C / w = j)
    (h1 : (B : ℤ) - (A : ℤ) = T) (h2 : (A : ℤ) + (C : ℤ) - 2 * (B : ℤ) = 2 * S) :
    S < (w : ℤ) ∧ |T| < (w : ℤ) := by
  have ha1 := Nat.div_add_mod A w
  have hb1 := Nat.div_add_mod B w
  have hc1 := Nat.div_add_mod C w
  have ha2 := Nat.mod_lt A hw
  have hb2 := Nat.mod_lt B hw
  have hc2 := Nat.mod_lt C hw
  rw [hA] at ha1
  rw [hB] at hb1
  rw [hC] at hc1
  generalize w * j = t at ha1 hb1 hc1
  generalize A % w = ra at ha1 ha2
  generalize B % w = rb at hb1 hb2
  generalize C % w = rc at hc1 hc2
  refine ⟨by omega, ?_⟩
  rw [abs_lt]
  constructor <;> omega

lemma zg (k w : ℕ) (hw : 0 < w) (a b c : Fin k → ℕ) (habc : a + c = b + b)
    (ha : xs a / w = xs b / w) (hc : xs c / w = xs b / w) :
    ∑ i, ((b i : ℤ) - (a i : ℤ)) ^ 2 < (w : ℤ) ∧
    |2 * ∑ i, (a i : ℤ) * ((b i : ℤ) - (a i : ℤ)) + ∑ i, ((b i : ℤ) - (a i : ℤ)) ^ 2| < (w : ℤ) := by
  have hc' : ∀ i, (c i : ℤ) = 2 * (b i : ℤ) - (a i : ℤ) := by
    intro i
    have h := congrFun habc i
    simp only [Pi.add_apply] at h
    omega
  have h1 : ((xs b : ℕ) : ℤ) - ((xs a : ℕ) : ℤ) =
      2 * ∑ i, (a i : ℤ) * ((b i : ℤ) - (a i : ℤ)) + ∑ i, ((b i : ℤ) - (a i : ℤ)) ^ 2 := by
    unfold xs
    push_cast
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have h2 : ((xs a : ℕ) : ℤ) + ((xs c : ℕ) : ℤ) - 2 * ((xs b : ℕ) : ℤ) =
      2 * ∑ i, ((b i : ℤ) - (a i : ℤ)) ^ 2 := by
    unfold xs
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [hc' i]
    ring
  exact zn w (xs a) (xs b) (xs c) (xs b / w) _ _ hw ha rfl hc h1 h2

end AN

-- zs
section BC

/-- The short vectors of `zm`. -/
def xp (k w : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k => Icc (-(w : ℤ)) (w : ℤ)).filter
    (fun y : Fin k → ℤ => ∑ i, y i ^ 2 < (w : ℤ))

/-- The slab of `zf`. -/
def xb (k d w : ℕ) (y : Fin k → ℤ) : Finset (Fin k → ℕ) :=
  (Behrend.box k d).filter (fun a : Fin k → ℕ =>
    |2 * ∑ i, (a i : ℤ) * y i + ∑ i, y i ^ 2| < (w : ℤ))

lemma zo (k d w : ℕ) (hw : 0 < w) :
    xt k d w ⊆ ((xp k w).filter (fun y => y ≠ 0)).biUnion (xb k d w) := by
  intro a ha
  unfold xt at ha
  rw [mem_filter] at ha
  obtain ⟨hab, b, -, c, -, hne, habc, h1, h2⟩ := ha
  obtain ⟨hs, hslab⟩ := zg k w hw a b c habc h1 h2
  rw [mem_biUnion]
  refine ⟨fun i => (b i : ℤ) - (a i : ℤ), ?_, ?_⟩
  · rw [mem_filter]
    refine ⟨?_, ?_⟩
    · unfold xp
      rw [mem_filter]
      refine ⟨?_, hs⟩
      rw [Fintype.mem_piFinset]
      intro i
      have hle : ((b i : ℤ) - (a i : ℤ)) ^ 2 ≤ ∑ j, ((b j : ℤ) - (a j : ℤ)) ^ 2 :=
        single_le_sum (f := fun j => ((b j : ℤ) - (a j : ℤ)) ^ 2)
          (fun j _ => sq_nonneg _) (mem_univ i)
      have hp := Int.le_self_sq ((b i : ℤ) - (a i : ℤ))
      have hn := Int.le_self_sq (-((b i : ℤ) - (a i : ℤ)))
      rw [neg_sq] at hn
      rw [mem_Icc]
      constructor <;> linarith
    · intro h0
      apply hne
      funext i
      have := congrFun h0 i
      simp only [Pi.zero_apply] at this
      omega
  · unfold xb
    rw [mem_filter]
    exact ⟨hab, hslab⟩

lemma zs (k d w : ℕ) (hw : 0 < w) :
    (xt k d w).card * 15 ^ k ≤ w * d ^ (k - 1) * (16 ^ w * 17 ^ k) := by
  have h1 : (xt k d w).card ≤ ((xp k w).filter (fun y => y ≠ 0)).card * (w * d ^ (k - 1)) := by
    refine (card_le_card (zo k d w hw)).trans ?_
    apply card_biUnion_le_card_mul
    intro y hy
    rw [mem_filter] at hy
    exact zf k d w y hy.2
  have h2 : ((xp k w).filter (fun y => y ≠ 0)).card ≤ (xp k w).card :=
    card_le_card (filter_subset _ _)
  have h3 : (xp k w).card * 15 ^ k ≤ 16 ^ w * 17 ^ k := zm k w
  calc (xt k d w).card * 15 ^ k
      ≤ ((xp k w).card * (w * d ^ (k - 1))) * 15 ^ k :=
        Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_right _ h2))
    _ = (w * d ^ (k - 1)) * ((xp k w).card * 15 ^ k) := by ring
    _ ≤ w * d ^ (k - 1) * (16 ^ w * 17 ^ k) := Nat.mul_le_mul_left _ h3

end BC

-- zt
section BF

open Finset

lemma zt (k d w : ℕ) (hw : 0 < w) :
    ∃ S : Finset (Fin k → ℕ), S ⊆ Behrend.box k d ∧ ThreeAPFree (S : Set (Fin k → ℕ)) ∧
      d ^ k ≤ (k * d ^ 2 / w + 1) * S.card + (xt k d w).card := by
  classical
  set R := Behrend.box k d \ xt k d w with hR
  set J := range (k * d ^ 2 / w + 1) with hJ
  have hmaps : (R : Set (Fin k → ℕ)).MapsTo (fun x => xs x / w) (J : Set ℕ) := by
    intro x hx
    have hxbox : x ∈ Behrend.box k d := (mem_sdiff.1 (mem_coe.1 hx)).1
    have h1 : xs x ≤ k * (d - 1) ^ 2 := Behrend.sum_sq_le_of_mem_box hxbox
    have h2 : k * (d - 1) ^ 2 ≤ k * d ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    have h3 : xs x / w ≤ k * d ^ 2 / w := Nat.div_le_div_right (h1.trans h2)
    simp only [hJ, coe_range, Set.mem_Iio]
    omega
  have hJne : J.Nonempty := ⟨0, by simp [hJ]⟩
  obtain ⟨j, -, hjmax⟩ := exists_max_image J
    (fun j => (R.filter (fun x => xs x / w = j)).card) hJne
  refine ⟨R.filter (fun x => xs x / w = j), ?_, ?_, ?_⟩
  · intro x hx
    exact (mem_sdiff.1 (mem_filter.1 hx).1).1
  · intro a ha b hb c hc habc
    simp only [coe_filter, Set.mem_ofPred_eq, hR, mem_sdiff] at ha hb hc
    by_contra hab
    apply ha.1.2
    unfold xt
    rw [mem_filter]
    exact ⟨ha.1.1, b, hb.1.1, c, hc.1.1, hab, habc, by rw [ha.2, hb.2], by rw [hc.2, hb.2]⟩
  · have hsum := card_eq_sum_card_fiberwise hmaps
    have hle : ∑ b ∈ J, (R.filter (fun x => xs x / w = b)).card ≤
        J.card * (R.filter (fun x => xs x / w = j)).card := by
      have := sum_le_card_nsmul J (fun b => (R.filter (fun x => xs x / w = b)).card)
        _ hjmax
      simpa using this
    have hbox : (Behrend.box k d).card ≤ R.card + (xt k d w).card :=
      card_le_card_sdiff_add_card
    rw [Behrend.card_box] at hbox
    have hJc : J.card = k * d ^ 2 / w + 1 := by simp [hJ]
    rw [hJc] at hle
    omega

end BF

-- xd
section NU

lemma xc (q : ℕ) (hq : 1 ≤ q) :
    65536 * (q + 1) ^ 2 * (256 * 289 ^ 64) ^ q ≤ (450 ^ 64) ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h4 : (n + 1 + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by nlinarith
    have hc : 4 * (256 * 289 ^ 64) ≤ 450 ^ 64 := by norm_num
    calc 65536 * (n + 1 + 1) ^ 2 * (256 * 289 ^ 64) ^ (n + 1)
        ≤ 65536 * (4 * (n + 1) ^ 2) * (256 * 289 ^ 64) ^ (n + 1) := by
          gcongr
      _ = (65536 * (n + 1) ^ 2 * (256 * 289 ^ 64) ^ n) * (4 * (256 * 289 ^ 64)) := by
          rw [pow_succ]; ring
      _ ≤ (450 ^ 64) ^ n * 450 ^ 64 := Nat.mul_le_mul ih hc
      _ = (450 ^ 64) ^ (n + 1) := (pow_succ _ _).symm

lemma xm (k : ℕ) (hk : 64 ≤ k) :
    256 * (k / 64 + 1) ^ 2 * 256 ^ (k / 64 + 1) * 289 ^ k ≤ 450 ^ k := by
  obtain ⟨q, r, hq, hkqr⟩ : ∃ q r : ℕ, 1 ≤ q ∧ k = 64 * q + r ∧ k / 64 = q :=
    ⟨k / 64, k % 64, by omega, by omega, rfl⟩
  rw [hkqr.2]
  have e1 : (289 : ℕ) ^ k = (289 ^ 64) ^ q * 289 ^ r := by
    rw [← pow_mul, ← pow_add, ← hkqr.1]
  have e2 : (450 : ℕ) ^ k = (450 ^ 64) ^ q * 450 ^ r := by
    rw [← pow_mul, ← pow_add, ← hkqr.1]
  have hid : ∀ a b : ℕ, 256 * (q + 1) ^ 2 * 256 ^ (q + 1) * (a ^ q * b) =
      (65536 * (q + 1) ^ 2 * (256 * a) ^ q) * b := by
    intro a b; rw [mul_pow, pow_succ]; ring
  have hr : (289 : ℕ) ^ r ≤ 450 ^ r := Nat.pow_le_pow_left (by norm_num) _
  rw [e1, e2, hid]
  exact Nat.mul_le_mul (xc q hq) hr

lemma xd : ∃ k₀ : ℕ, ∀ k m : ℕ, k₀ ≤ k → k ≤ 2 * m + 4 →
    4 * ((k / 64 + 1) * (16 ^ (k / 64 + 1) * 17 ^ k)) ≤ 2 ^ m * 15 ^ k := by
  refine ⟨64, ?_⟩
  intro k m hk hkm
  have hmain := xm k hk
  rw [← Nat.pow_le_pow_iff_left (n := 2) (by norm_num)]
  have hL : (4 * ((k / 64 + 1) * (16 ^ (k / 64 + 1) * 17 ^ k))) ^ 2 =
      16 * ((k / 64 + 1) ^ 2 * 256 ^ (k / 64 + 1) * 289 ^ k) := by
    rw [mul_pow, mul_pow, mul_pow, pow_right_comm 16, pow_right_comm 17]
    norm_num
    ring
  have hR : (2 ^ m * 15 ^ k) ^ 2 = 4 ^ m * 225 ^ k := by
    rw [mul_pow, pow_right_comm 2, pow_right_comm 15]
    norm_num
  have h2k : (2 : ℕ) ^ k ≤ 16 * 4 ^ m := by
    calc (2 : ℕ) ^ k ≤ 2 ^ (2 * m + 4) := Nat.pow_le_pow_right (by norm_num) hkm
      _ = 16 * 4 ^ m := by rw [pow_add, pow_mul]; norm_num; ring
  have h450 : (450 : ℕ) ^ k = 2 ^ k * 225 ^ k := by
    rw [← mul_pow]; norm_num
  rw [hL, hR]
  have : 16 * (16 * ((k / 64 + 1) ^ 2 * 256 ^ (k / 64 + 1) * 289 ^ k)) ≤
      16 * (4 ^ m * 225 ^ k) := by
    calc 16 * (16 * ((k / 64 + 1) ^ 2 * 256 ^ (k / 64 + 1) * 289 ^ k))
        = 256 * (k / 64 + 1) ^ 2 * 256 ^ (k / 64 + 1) * 289 ^ k := by ring
      _ ≤ 450 ^ k := hmain
      _ = 2 ^ k * 225 ^ k := h450
      _ ≤ (16 * 4 ^ m) * 225 ^ k := Nat.mul_le_mul_right _ h2k
      _ = 16 * (4 ^ m * 225 ^ k) := by ring
  omega

end NU

-- zh
section BN

lemma zh (k d : ℕ) (hd : 1 ≤ d) (S₀ : Finset (Fin k → ℕ)) (hS₀ : S₀ ⊆ Behrend.box k d)
    (hfree : ThreeAPFree (S₀ : Set (Fin k → ℕ))) :
    ∃ S : Finset ℕ, S ⊆ range ((2 * d) ^ k) ∧ ThreeAPFree (S : Set ℕ) ∧
      S.card = S₀.card := by
  classical
  refine ⟨S₀.image (Behrend.map (2 * d - 1)), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    rw [mem_range]
    have h1 := Behrend.map_le_of_mem_box (hS₀ hx)
    have h2 : (∑ i : Fin k, (d - 1) * (2 * (d - 1) + 1) ^ (i : ℕ)) < (2 * (d - 1) + 1) ^ k :=
      Behrend.sum_lt
    have he : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
    rw [he] at h2
    have h3 : (2 * d - 1) ^ k ≤ (2 * d) ^ k := Nat.pow_le_pow_left (Nat.sub_le _ _) _
    omega
  · rw [coe_image]
    apply ThreeAPFree.image' (α := Fin k → ℕ) (β := ℕ) (s := (S₀ : Set (Fin k → ℕ)))
      (Behrend.map (2 * d - 1)) (Behrend.map_injOn.mono _) hfree
    rw [Set.add_subset_iff]
    intro a ha b hb i
    have hai := Behrend.mem_box.1 (hS₀ ha) i
    have hbi := Behrend.mem_box.1 (hS₀ hb) i
    show a i + b i < 2 * d - 1
    omega
  · apply card_image_of_injOn
    apply Behrend.map_injOn.mono
    intro x hx i
    have := Behrend.mem_box.1 (hS₀ hx) i
    omega

end BN

-- zc
section BS

theorem zu (k₀ : ℕ) (hnum : ∀ k m : ℕ, k₀ ≤ k → k ≤ 2 * m + 4 →
    4 * ((k / 64 + 1) * (16 ^ (k / 64 + 1) * 17 ^ k)) ≤ 2 ^ m * 15 ^ k)
    (k m : ℕ) (hk : 1 ≤ k) (hk0 : k₀ ≤ k) (hkm : k ≤ 2 * m + 4) :
    ∃ S : Finset ℕ, S ⊆ range ((2 * 2 ^ m) ^ k) ∧ ThreeAPFree (S : Set ℕ) ∧
      3 * (2 ^ m) ^ k ≤ 256 * (2 ^ m) ^ 2 * S.card := by
  set d : ℕ := 2 ^ m with hd
  set w : ℕ := k / 64 + 1 with hw
  have hw0 : 0 < w := by omega
  have hd1 : 1 ≤ d := Nat.one_le_two_pow
  obtain ⟨S₀, hS₀box, hS₀free, hS₀⟩ := zt k d w hw0
  have hbad := zs k d w hw0
  have hn := hnum k m hk0 hkm
  -- 4 |xt| ≤ d ^ k
  have hdk : d ^ (k - 1) * d = d ^ k := by
    rw [← pow_succ]; congr 1; omega
  have h4bad : 4 * (xt k d w).card ≤ d ^ k := by
    have h1 : 4 * (xt k d w).card * 15 ^ k ≤ d ^ k * 15 ^ k := by
      calc 4 * (xt k d w).card * 15 ^ k = 4 * ((xt k d w).card * 15 ^ k) := by ring
        _ ≤ 4 * (w * d ^ (k - 1) * (16 ^ w * 17 ^ k)) := Nat.mul_le_mul_left _ hbad
        _ = d ^ (k - 1) * (4 * (w * (16 ^ w * 17 ^ k))) := by ring
        _ ≤ d ^ (k - 1) * (2 ^ m * 15 ^ k) := Nat.mul_le_mul_left _ hn
        _ = d ^ (k - 1) * d * 15 ^ k := by rw [hd]; ring
        _ = d ^ k * 15 ^ k := by rw [hdk]
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  -- k d² / w + 1 ≤ 64 d²
  have hfac : k * d ^ 2 / w + 1 ≤ 64 * d ^ 2 := by
    have hd2 : 0 < d ^ 2 := by positivity
    have hkw : k < 64 * w := by omega
    have : k * d ^ 2 / w < 64 * d ^ 2 := by
      rw [Nat.div_lt_iff_lt_mul hw0]
      calc k * d ^ 2 < 64 * w * d ^ 2 := Nat.mul_lt_mul_of_pos_right hkw hd2
        _ = 64 * d ^ 2 * w := by ring
    omega
  obtain ⟨S, hSr, hSfree, hScard⟩ := zh k d hd1 S₀ hS₀box hS₀free
  refine ⟨S, hSr, hSfree, ?_⟩
  rw [hScard]
  have h2 : (k * d ^ 2 / w + 1) * S₀.card ≤ 64 * d ^ 2 * S₀.card := Nat.mul_le_mul_right _ hfac
  have : 4 * d ^ k ≤ 4 * (64 * d ^ 2 * S₀.card) + d ^ k := by omega
  calc 3 * d ^ k ≤ 4 * (64 * d ^ 2 * S₀.card) := by omega
    _ = 256 * d ^ 2 * S₀.card := by ring

lemma zc : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ k m : ℕ, 1 ≤ k → 2 * m ≤ k → k ≤ 2 * m + 4 →
    ∃ S : Finset ℕ, S ⊆ range ((2 * 2 ^ m) ^ k) ∧ ThreeAPFree (S : Set ℕ) ∧
      c₀ * ((2:ℝ) ^ m) ^ k ≤ (S.card : ℝ) * ((2:ℝ) ^ m) ^ 2 := by
  obtain ⟨k₀, hnum⟩ := xd
  refine ⟨(1 / 2 : ℝ) ^ (k₀ ^ 2) / 100, by positivity, ?_⟩
  intro k m hk hmk hkm
  have hc1 : (1 / 2 : ℝ) ^ (k₀ ^ 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ k := by positivity
  rcases lt_or_ge k k₀ with hlt | hge
  · -- small case: S = {0}
    refine ⟨{0}, ?_, ?_, ?_⟩
    · intro x hx
      rw [mem_singleton] at hx
      subst hx
      rw [mem_range]; positivity
    · rw [coe_singleton]; exact threeAPFree_singleton 0
    · rw [card_singleton, Nat.cast_one, one_mul]
      have hmk2 : m * k ≤ k₀ ^ 2 := by
        have : m ≤ k₀ := by omega
        rw [sq]; exact Nat.mul_le_mul this hlt.le
      have hb : (1 / 2 : ℝ) ^ (k₀ ^ 2) * ((2 : ℝ) ^ m) ^ k ≤ 1 := by
        rw [← pow_mul]
        calc (1 / 2 : ℝ) ^ (k₀ ^ 2) * 2 ^ (m * k)
            ≤ (1 / 2 : ℝ) ^ (m * k) * 2 ^ (m * k) := by
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmk2) (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      calc (1 / 2 : ℝ) ^ (k₀ ^ 2) / 100 * ((2 : ℝ) ^ m) ^ k
          ≤ (1 / 2 : ℝ) ^ (k₀ ^ 2) * ((2 : ℝ) ^ m) ^ k := by
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k₀ ^ 2) * ((2 : ℝ) ^ m) ^ k := by positivity
            linarith
        _ ≤ 1 := hb
        _ ≤ _ := h1
  · obtain ⟨S, hSr, hSfree, hS⟩ := zu k₀ hnum k m hk hge hkm
    refine ⟨S, hSr, hSfree, ?_⟩
    have hR : (3 : ℝ) * ((2 : ℝ) ^ m) ^ k ≤ 256 * ((2 : ℝ) ^ m) ^ 2 * (S.card : ℝ) := by
      exact_mod_cast hS
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) * ((2 : ℝ) ^ m) ^ 2 := by positivity
    have hc2 : (1 / 2 : ℝ) ^ (k₀ ^ 2) / 100 * ((2 : ℝ) ^ m) ^ k ≤ ((2 : ℝ) ^ m) ^ k / 100 := by
      have := mul_le_mul_of_nonneg_right hc1 hpos.le
      linarith
    nlinarith

end BS

-- zv
section DE

open Finset

lemma zv (B : Finset ℕ) :
    ∃ B' : Finset ℕ, B' ⊆ B ∧ ThreeAPFree (B' : Set ℕ) ∧ B.card ≤ B'.card + xu B := by
  classical
  refine ⟨B.filter (fun x => ¬ ∃ v ∈ B, x ≠ v ∧ ∃ w ∈ B, x + v = 2 * w),
    filter_subset _ _, ?_, ?_⟩
  · intro a ha b hb c hc habc
    simp only [coe_filter, Set.mem_ofPred_eq] at ha hb hc
    by_contra hab
    have hac : a ≠ c := by
      rintro rfl
      exact hab (by omega)
    exact ha.2 ⟨c, hc.1, hac, b, hb.1, by omega⟩
  · have hsub : B.filter (fun x => ∃ v ∈ B, x ≠ v ∧ ∃ w ∈ B, x + v = 2 * w) ⊆
        ((B ×ˢ B).filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ ∃ w ∈ B, p.1 + p.2 = 2 * w)).image
          Prod.fst := by
      intro x hx
      simp only [mem_filter] at hx
      obtain ⟨hxB, v, hvB, hxv, w, hwB, hw⟩ := hx
      simp only [mem_image, mem_filter, mem_product, Prod.exists]
      exact ⟨x, v, ⟨⟨hxB, hvB⟩, hxv, w, hwB, hw⟩, rfl⟩
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := ((B ×ˢ B).filter
      (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ ∃ w ∈ B, p.1 + p.2 = 2 * w))) (f := Prod.fst)
    have h3 := card_filter_add_card_filter_not
      (s := B) (fun x => ∃ v ∈ B, x ≠ v ∧ ∃ w ∈ B, x + v = 2 * w)
    unfold xu
    omega

end DE

-- xi
section BL

/-- Uniqueness of quotient and remainder by `2 W`. -/
lemma xe (W a b j j' : ℕ) (hj : j < 2 * W) (hj' : j' < 2 * W)
    (h : 2 * W * a + j = 2 * W * b + j') : a = b ∧ j = j' := by
  have hW : 0 < 2 * W := by omega
  have h1 : (2 * W * a + j) / (2 * W) = a := by
    rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hj, add_zero]
  have h2 : (2 * W * b + j') / (2 * W) = b := by
    rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hj', add_zero]
  have hab : a = b := by rw [← h1, ← h2, h]
  subst hab
  exact ⟨rfl, by omega⟩

lemma zw (W a b : ℕ) (h1 : a / (2 * W) = b / (2 * W)) (h2 : a % (2 * W) = b % (2 * W)) :
    a = b := by
  rw [← Nat.div_add_mod a (2 * W), ← Nat.div_add_mod b (2 * W), h1, h2]

/-- The blown-up set. -/
def xf (P W : ℕ) (S : Finset ℕ) : Finset (ZMod P) :=
  (S ×ˢ range W).image (fun p : ℕ × ℕ => ((2 * W * p.1 + p.2 : ℕ) : ZMod P))

lemma xn (P M W : ℕ) (hW : 4 * M * W ≤ P) (S : Finset ℕ) (hS : S ⊆ range M)
    (s j : ℕ) (hs : s ∈ S) (hj : j < W) : 2 * (2 * W * s + j) < P := by
  have hsM : s < M := mem_range.1 (hS hs)
  have h1 : 2 * W * (s + 1) ≤ 2 * W * M := Nat.mul_le_mul_left _ hsM
  have h2 : 2 * W * (s + 1) = 2 * W * s + 2 * W := by ring
  have h3 : 2 * (2 * W * M) = 4 * M * W := by ring
  omega

lemma xg (P : ℕ) [Fact P.Prime] (M W : ℕ) (hW : 4 * M * W ≤ P) (S : Finset ℕ)
    (hS : S ⊆ range M) (x : ZMod P) (hx : x ∈ xf P W S) :
    ∃ s ∈ S, ∃ j, j < W ∧ x.val = 2 * W * s + j ∧ 2 * x.val < P := by
  unfold xf at hx
  rw [mem_image] at hx
  obtain ⟨⟨s, j⟩, hp, rfl⟩ := hx
  simp only [mem_product, mem_range] at hp
  have h2lt := xn P M W hW S hS s j hp.1 hp.2
  have hlt : 2 * W * s + j < P := by omega
  refine ⟨s, hp.1, j, hp.2, ZMod.val_natCast_of_lt hlt, ?_⟩
  rw [ZMod.val_natCast_of_lt hlt]
  exact h2lt

lemma zp (P : ℕ) [Fact P.Prime] (M W : ℕ) (hW : 4 * M * W ≤ P) (S : Finset ℕ)
    (hS : S ⊆ range M) (x : ZMod P) (hx : x ∈ xf P W S) :
    x.val / (2 * W) ∈ S ∧ x.val % (2 * W) < W := by
  obtain ⟨s, hs, j, hj, hv, -⟩ := xg P M W hW S hS x hx
  have hW2 : 0 < 2 * W := by omega
  have hj2 : j < 2 * W := by omega
  rw [hv, Nat.mul_add_div hW2, Nat.div_eq_of_lt hj2, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj2]
  exact ⟨hs, hj⟩

lemma xh (P : ℕ) [Fact P.Prime] (M W : ℕ) (hW : 4 * M * W ≤ P) (S : Finset ℕ)
    (hS : S ⊆ range M) (hfree : ThreeAPFree (S : Set ℕ)) (x y z : ZMod P)
    (hx : x ∈ xf P W S) (hy : y ∈ xf P W S) (hz : z ∈ xf P W S)
    (hxyz : x + z = y + y) : y.val / (2 * W) = x.val / (2 * W) := by
  obtain ⟨s1, hs1, j1, hj1, hv1, hl1⟩ := xg P M W hW S hS x hx
  obtain ⟨s2, hs2, j2, hj2, hv2, hl2⟩ := xg P M W hW S hS y hy
  obtain ⟨s3, hs3, j3, hj3, hv3, hl3⟩ := xg P M W hW S hS z hz
  have hnat : x.val + z.val = y.val + y.val := by
    have h := congrArg ZMod.val hxyz
    rw [ZMod.val_add, ZMod.val_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hsum : 2 * W * (s1 + s3) + (j1 + j3) = 2 * W * (s2 + s2) + (j2 + j2) := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hk := (xe W (s1 + s3) (s2 + s2) (j1 + j3) (j2 + j2) (by omega) (by omega) hsum).1
  have h12 : s1 = s2 := hfree (mem_coe.2 hs1) (mem_coe.2 hs2)
    (mem_coe.2 hs3) hk
  have hW2 : 0 < 2 * W := by omega
  rw [hv1, hv2, Nat.mul_add_div hW2, Nat.mul_add_div hW2, Nat.div_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega), h12]

lemma xi (P : ℕ) [Fact P.Prime] (M W : ℕ) (hW : 4 * M * W ≤ P) (S : Finset ℕ)
    (hS : S ⊆ range M) (hfree : ThreeAPFree (S : Set ℕ)) :
    ∃ S' : Finset (ZMod P), S'.card = S.card * W ∧ xv S' ≤ S.card * W ^ 2 := by
  classical
  refine ⟨xf P W S, ?_, ?_⟩
  · unfold xf
    rw [card_image_of_injOn, card_product, card_range]
    rintro ⟨s, j⟩ hp ⟨s', j'⟩ hp' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hp hp'
    have hl := xn P M W hW S hS s j hp.1 hp.2
    have hl' := xn P M W hW S hS s' j' hp'.1 hp'.2
    have h' := congrArg ZMod.val h
    simp only at h'
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h'
    obtain ⟨h1, h2⟩ := xe W s s' j j' (by omega) (by omega) h'
    rw [h1, h2]
  · unfold xv
    have hcard : S.card * W ^ 2 = (S ×ˢ (range W ×ˢ range W)).card := by
      rw [card_product, card_product, card_range]; ring
    rw [hcard]
    apply card_le_card_of_injOn
      (fun p : ZMod P × ZMod P =>
        (p.1.val / (2 * W), (p.1.val % (2 * W), (p.1 + p.2).val % (2 * W))))
    · rintro ⟨x, t⟩ hp
      simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true]
        at hp
      obtain ⟨hx, -, hy, -⟩ := hp
      have hdx := zp P M W hW S hS x hx
      have hdy := zp P M W hW S hS (x + t) hy
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
      exact ⟨hdx.1, hdx.2, hdy.2⟩
    · rintro ⟨x, t⟩ hp ⟨x', t'⟩ hp' h
      simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true]
        at hp hp'
      obtain ⟨hx, -, hy, hz⟩ := hp
      obtain ⟨hx', -, hy', hz'⟩ := hp'
      simp only [Prod.mk.injEq] at h
      obtain ⟨hq, hr, hr2⟩ := h
      have hm := xh P M W hW S hS hfree x (x + t) (x + 2 * t) hx hy hz (by ring)
      have hm' := xh P M W hW S hS hfree x' (x' + t') (x' + 2 * t') hx' hy' hz' (by ring)
      have hxx : x = x' := ZMod.val_injective P (zw W _ _ hq hr)
      have hyy : x + t = x' + t' :=
        ZMod.val_injective P (zw W _ _ (by rw [hm, hm', hq]) hr2)
      subst hxx
      have htt : t = t' := add_left_cancel hyy
      rw [htt]
end BL

-- zk
section AF

/-- The affine maps `x ↦ a x + b` with `a ≠ 0`, as pairs `(a, b)`. -/
def xo (P : ℕ) [NeZero P] : Finset (ZMod P × ZMod P) :=
  ((univ : Finset (ZMod P)).erase 0) ×ˢ (univ : Finset (ZMod P))

/-- The pullback of `S'` to `A` under the affine map `ω`. -/
def xq (P : ℕ) [NeZero P] (A : Finset ℕ) (S' : Finset (ZMod P)) (ω : ZMod P × ZMod P) :
    Finset ℕ :=
  A.filter (fun x => ω.1 * (x : ZMod P) + ω.2 ∈ S')

lemma zx (P : ℕ) [NeZero P] (A : Finset ℕ) (S' : Finset (ZMod P)) (ω : ZMod P × ZMod P)
    (x : ℕ) : x ∈ xq P A S' ω ↔ x ∈ A ∧ ω.1 * (x : ZMod P) + ω.2 ∈ S' := by
  unfold xq
  exact mem_filter

lemma zi (P : ℕ) [Fact P.Prime] : (xo P).card = (P - 1) * P := by
  unfold xo
  rw [card_product, card_erase_of_mem (mem_univ _), card_univ,
    ZMod.card]

lemma zj (P : ℕ) [Fact P.Prime] {u w : ℕ} (hu : u < P) (hw : w < P) (h : u ≠ w) :
    ((w : ZMod P) - (u : ZMod P)) ≠ 0 := by
  intro h0
  have h1 : (w : ZMod P) = (u : ZMod P) := sub_eq_zero.1 h0
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw] at h1
  exact h h1.symm

lemma ze (P : ℕ) [Fact P.Prime] (A : Finset ℕ) (S' : Finset (ZMod P)) :
    ∑ ω ∈ xo P, (xq P A S' ω).card = (P - 1) * A.card * S'.card := by
  have h1 : ∀ x : ℕ, ((xo P).filter
      (fun ω => ω.1 * (x : ZMod P) + ω.2 ∈ S')).card = (P - 1) * S'.card := by
    intro x
    have h : ((xo P).filter (fun ω => ω.1 * (x : ZMod P) + ω.2 ∈ S')).card
        = ((((univ : Finset (ZMod P)).erase 0) ×ˢ S')).card := by
      apply card_bij' (fun ω _ => (ω.1, ω.1 * (x : ZMod P) + ω.2))
        (fun q _ => (q.1, q.2 - q.1 * (x : ZMod P)))
      · rintro ⟨a, b⟩ h
        simp only [xo, mem_filter, mem_product, mem_erase,
          mem_univ, and_true] at h ⊢
        exact h
      · rintro ⟨a, s⟩ h
        simp only [xo, mem_filter, mem_product, mem_erase,
          mem_univ, and_true] at h ⊢
        refine ⟨h.1, ?_⟩
        have : a * (x : ZMod P) + (s - a * (x : ZMod P)) = s := by ring
        rw [this]; exact h.2
      · rintro ⟨a, b⟩ h
        simp
      · rintro ⟨a, s⟩ h
        simp
    rw [h, card_product, card_erase_of_mem (mem_univ _), card_univ,
      ZMod.card]
  calc ∑ ω ∈ xo P, (xq P A S' ω).card
      = ∑ ω ∈ xo P, ∑ x ∈ A, if ω.1 * (x : ZMod P) + ω.2 ∈ S' then 1 else 0 := by
        refine sum_congr rfl fun ω _ => ?_
        rw [xq, card_filter]
    _ = ∑ x ∈ A, ∑ ω ∈ xo P, if ω.1 * (x : ZMod P) + ω.2 ∈ S' then 1 else 0 :=
        sum_comm
    _ = ∑ x ∈ A, (P - 1) * S'.card := by
        refine sum_congr rfl fun x _ => ?_
        rw [← card_filter, h1]
    _ = (P - 1) * A.card * S'.card := by
        rw [sum_const, smul_eq_mul]; ring

lemma zq (P : ℕ) [Fact P.Prime] (A : Finset ℕ) (hA : ∀ x ∈ A, x < P)
    (S' : Finset (ZMod P)) :
    ∑ ω ∈ xo P, xu (xq P A S' ω) ≤ xu A * xv S' := by
  unfold xu xv
  rw [← card_sigma, ← card_product]
  apply card_le_card_of_injOn
    (fun z : (_ : ZMod P × ZMod P) × (ℕ × ℕ) => (z.2, (z.1.1 * (z.2.1 : ZMod P) + z.1.2,
      z.1.1 * ((((z.2.1 + z.2.2) / 2 : ℕ) : ZMod P) - (z.2.1 : ZMod P)))))
  · rintro ⟨⟨a, b⟩, ⟨u, v⟩⟩ h
    simp only [mem_coe, mem_sigma, xo, zx,
      mem_filter, mem_product, mem_erase, mem_univ, and_true] at h
    obtain ⟨ha, ⟨⟨huA, huS⟩, hvA, hvS⟩, huv, w, ⟨hwA, hwS⟩, hw⟩ := h
    have hw2 : (u + v) / 2 = w := by omega
    have huw : u ≠ w := by omega
    have hcast : (u : ZMod P) + (v : ZMod P) = 2 * (w : ZMod P) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod P) hw
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter,
      mem_product, mem_univ, and_true, hw2]
    refine ⟨⟨⟨huA, hvA⟩, huv, w, hwA, hw⟩, huS, ?_, ?_, ?_⟩
    · exact mul_ne_zero ha (zj P (hA u huA) (hA w hwA) huw)
    · have : a * (u : ZMod P) + b + a * ((w : ZMod P) - (u : ZMod P)) = a * (w : ZMod P) + b := by
        ring
      rw [this]; exact hwS
    · have : a * (u : ZMod P) + b + 2 * (a * ((w : ZMod P) - (u : ZMod P)))
          = a * (v : ZMod P) + b := by
        linear_combination (-a) * hcast
      rw [this]; exact hvS
  · rintro ⟨⟨a, b⟩, ⟨u, v⟩⟩ h ⟨⟨a', b'⟩, ⟨u', v'⟩⟩ h' heq
    simp only [mem_coe, mem_sigma, xo, zx,
      mem_filter, mem_product, mem_erase, mem_univ, and_true] at h
    obtain ⟨ha, ⟨⟨huA, huS⟩, hvA, hvS⟩, huv, w, ⟨hwA, hwS⟩, hw⟩ := h
    have hw2 : (u + v) / 2 = w := by omega
    have huw : u ≠ w := by omega
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := heq
    rw [hw2] at h2
    have haa : a = a' := mul_right_cancel₀ (zj P (hA u huA) (hA w hwA) huw) h2
    subst haa
    have hbb : b = b' := add_left_cancel h1
    subst hbb
    rfl

/-- TAG `AF`. Averaging over the affine maps `x ↦ a x + b` of `ZMod P`, `a ≠ 0`. -/
lemma zk (P : ℕ) [Fact P.Prime] (A : Finset ℕ) (hA : ∀ x ∈ A, x < P)
    (S' : Finset (ZMod P)) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      (P - 1) * A.card * S'.card + P * (P - 1) * xu B ≤
        P * (P - 1) * B.card + xu A * xv S' := by
  have hP : P.Prime := Fact.out
  have hne : (xo P).Nonempty := by
    rw [← card_pos, zi]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hP.one_lt) hP.pos
  have h1 := ze P A S'
  have h2 := zq P A hA S'
  have key : ∑ ω ∈ xo P, ((P - 1) * A.card * S'.card + P * (P - 1) * xu (xq P A S' ω))
      ≤ ∑ ω ∈ xo P, (P * (P - 1) * (xq P A S' ω).card + xu A * xv S') := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const,
      ← mul_sum, ← mul_sum, h1, zi, smul_eq_mul, smul_eq_mul]
    have h3 := Nat.mul_le_mul_left (P * (P - 1)) h2
    nlinarith [h3]
  obtain ⟨ω, -, hω⟩ := exists_le_of_sum_le hne key
  exact ⟨xq P A S' ω, filter_subset _ _, hω⟩

end AF

-- za
section RE

theorem zy (P M W a s b b' n3A n3B m3 : ℕ)
    (h1 : (P - 1) * a * (s * W) + P * (P - 1) * n3B ≤ P * (P - 1) * b + n3A * m3)
    (h2 : b ≤ b' + n3B) (h3 : n3A ≤ M * a) (h4 : m3 ≤ s * W ^ 2)
    (h5 : 4 * M * W ≤ P) (h6 : P ≤ 8 * M * W) (h7 : 8 ≤ P) (hW : 0 < W) :
    a * s ≤ 32 * M * b' := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  have hb : (Q + 1) * Q * b ≤ (Q + 1) * Q * b' + (Q + 1) * Q * n3B := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ h2
  have hm : n3A * m3 ≤ (M * a) * (s * W ^ 2) := Nat.mul_le_mul h3 h4
  have hm2 : 4 * ((M * a) * (s * W ^ 2)) ≤ (Q + 1) * (a * s * W) := by
    have := Nat.mul_le_mul_right (a * s * W) h5
    calc 4 * ((M * a) * (s * W ^ 2)) = 4 * M * W * (a * s * W) := by ring
      _ ≤ _ := this
  -- X = a s W
  have hX : 4 * (Q * (a * s * W)) ≤ 4 * ((Q + 1) * Q * b') + (Q + 1) * (a * s * W) := by
    have e : Q * a * (s * W) = Q * (a * s * W) := by ring
    rw [e] at h1
    omega
  -- (3Q - 1) X ≤ 4 (Q+1) Q b', and 2 (Q+1) ≤ 3Q - 1
  have hX2 : 2 * (Q + 1) * (a * s * W) ≤ 4 * ((Q + 1) * Q * b') := by
    have : 2 * (Q + 1) * (a * s * W) + (Q + 1) * (a * s * W) ≤ 4 * (Q * (a * s * W)) := by
      have : 3 * (Q + 1) ≤ 4 * Q := by omega
      calc 2 * (Q + 1) * (a * s * W) + (Q + 1) * (a * s * W) = 3 * (Q + 1) * (a * s * W) := by ring
        _ ≤ 4 * Q * (a * s * W) := Nat.mul_le_mul_right _ this
        _ = 4 * (Q * (a * s * W)) := by ring
    omega
  have hX3 : a * s * W ≤ 2 * (Q + 1) * b' := by
    have e : 4 * ((Q + 1) * Q * b') = (Q + 1) * (4 * Q * b') := by ring
    have e2 : 2 * (Q + 1) * (a * s * W) = (Q + 1) * (2 * (a * s * W)) := by ring
    rw [e, e2] at hX2
    have := Nat.le_of_mul_le_mul_left hX2 (by omega)
    have : Q * b' ≤ (Q + 1) * b' := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hX4 : a * s * W ≤ 16 * M * b' * W := by
    have := Nat.mul_le_mul_right (2 * b') h6
    calc a * s * W ≤ 2 * (Q + 1) * b' := hX3
      _ = (Q + 1) * (2 * b') := by ring
      _ ≤ 8 * M * W * (2 * b') := this
      _ = 16 * M * b' * W := by ring
  have := Nat.le_of_mul_le_mul_right hX4 hW
  nlinarith

lemma za (M : ℕ) (hM : 1 ≤ M) (S : Finset ℕ) (hS : S ⊆ range M)
    (hfree : ThreeAPFree (S : Set ℕ)) (A : Finset ℕ) (hA : xu A ≤ M * A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ ThreeAPFree (B : Set ℕ) ∧ A.card * S.card ≤ 32 * M * B.card := by
  obtain ⟨P, hPge, hP⟩ := Nat.exists_infinite_primes (8 * M + A.sup id + 1)
  have : Fact P.Prime := ⟨hP⟩
  have hAP : ∀ x ∈ A, x < P := by
    intro x hx
    have : x ≤ A.sup id := le_sup (f := id) hx
    omega
  set W := P / (4 * M) with hWdef
  have h4M : 0 < 4 * M := by omega
  have h5 : 4 * M * W ≤ P := Nat.mul_div_le P (4 * M)
  have hlt : P < 4 * M * (W + 1) := by
    have := Nat.lt_mul_div_succ P h4M
    exact this
  have h6 : P ≤ 8 * M * W := by
    have : 8 * M ≤ P := by omega
    nlinarith
  have hW : 0 < W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · rw [h] at h6; omega
    · exact h
  obtain ⟨S', hS'card, hS'xv⟩ := xi P M W h5 S hS hfree
  obtain ⟨B, hBA, hB⟩ := zk P A hAP S'
  obtain ⟨B', hB'B, hB'free, hB'card⟩ := zv B
  refine ⟨B', hB'B.trans hBA, hB'free, ?_⟩
  rw [hS'card] at hB
  exact zy P M W A.card S.card B.card B'.card (xu A) (xu B) (xv S') hB hB'card hA hS'xv
    h5 h6 (by omega) hW

end RE

-- xj
section PA

lemma xj (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : ∃ k m : ℕ, 1 ≤ k ∧ 2 * m ≤ k ∧ k ≤ 2 * m + 4 ∧
    ℓ ≤ ((m : ℝ) + 1) * (k : ℝ) ∧ (k : ℝ) + 2 * (m : ℝ) ≤ 2 * Real.sqrt (2 * ℓ) + 1 := by
  set s := Real.sqrt (2 * ℓ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = 2 * ℓ := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ s := by nlinarith
  set k := ⌈s⌉₊ with hk
  have hk1 : s ≤ (k : ℝ) := Nat.le_ceil s
  have hk2 : (k : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0
  have hkpos : (0:ℝ) < k := by linarith
  have hk1' : 1 ≤ k := by
    have : (1:ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hq : 0 < ℓ / k := div_pos (by linarith) hkpos
  set c := ⌈ℓ / k⌉₊ with hc
  have hc1 : 1 ≤ c := Nat.ceil_pos.2 hq
  set m := c - 1 with hm
  have hmc : ((m : ℝ) + 1) = (c : ℝ) := by
    rw [hm]
    have : c - 1 + 1 = c := Nat.sub_add_cancel hc1
    exact_mod_cast this
  have hc_ge : ℓ / k ≤ (c : ℝ) := Nat.le_ceil _
  have hc_lt : (c : ℝ) < ℓ / k + 1 := Nat.ceil_lt_add_one hq.le
  have hA : ℓ ≤ ((m : ℝ) + 1) * k := by
    rw [hmc]
    rwa [div_le_iff₀ hkpos] at hc_ge
  have hB : (m : ℝ) * k < ℓ := by
    have h1 : (m : ℝ) < ℓ / k := by linarith
    rwa [lt_div_iff₀ hkpos] at h1
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have h2mk : 2 * (m : ℝ) < k := by nlinarith
  have h2ms : 2 * (m : ℝ) < s := by nlinarith
  have hk3 : (k : ℝ) ≤ 2 * m + 4 := by
    by_contra hcon0
    have hcon := lt_of_not_ge hcon0
    have h5 : (2 * m + 5 : ℝ) ≤ k := by
      have : 2 * m + 4 < k := by exact_mod_cast hcon
      have : 2 * m + 5 ≤ k := this
      exact_mod_cast this
    have hk1r : (1:ℝ) ≤ k := by exact_mod_cast hk1'
    have hsq : ((k : ℝ) - 1) * ((k : ℝ) - 1) < s * s := by nlinarith
    nlinarith
  refine ⟨k, m, hk1', ?_, ?_, hA, by linarith⟩
  · have : 2 * (m : ℝ) ≤ k := h2mk.le
    exact_mod_cast this
  · exact_mod_cast hk3

end PA

-- xk
section CT

lemma xk (A : Finset ℕ) :
    ((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card = xu A + A.card := by
  classical
  have hcongr : (A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w) =
      (A ×ˢ A).filter (fun p : ℕ × ℕ => ∃ w ∈ A, p.1 + p.2 = 2 * w) := by
    apply filter_congr
    rintro ⟨u, v⟩ _
    rfl
  rw [hcongr, ← card_filter_add_card_filter_not (s := filter (fun p : ℕ × ℕ => ∃ w ∈ A, p.1 + p.2 = 2 * w) (A ×ˢ A)) (fun p : ℕ × ℕ => p.1 ≠ p.2),
    filter_filter, filter_filter]
  unfold xu
  congr 1
  · congr 1
    apply filter_congr
    intro p _
    exact and_comm
  · apply card_nbij' Prod.fst (fun u => (u, u))
    · intro p hp
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp
      exact mem_coe.2 hp.1.1
    · intro u hu
      have hu' : u ∈ A := mem_coe.1 hu
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, ne_eq, not_not]
      refine ⟨⟨hu', hu'⟩, ⟨u, hu', by ring⟩, ?_⟩
      simp
    · intro p hp
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, ne_eq, not_not] at hp
      obtain ⟨a, b⟩ := p
      simp only at hp ⊢
      rw [hp.2.2]
    · intro u _
      rfl

end CT

-- zz
section PC

theorem xl (c₀ : ℝ)
    (hbs : ∀ k m : ℕ, 1 ≤ k → 2 * m ≤ k → k ≤ 2 * m + 4 →
      ∃ S : Finset ℕ, S ⊆ range ((2 * 2 ^ m) ^ k) ∧ ThreeAPFree (S : Set ℕ) ∧
        c₀ * ((2:ℝ) ^ m) ^ k ≤ (S.card : ℝ) * ((2:ℝ) ^ m) ^ 2)
    (A : Finset ℕ) (hA : A.Nonempty) (T : ℕ) (hT : T = xu A + A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ ThreeAPFree (B : Set ℕ) ∧
      c₀ / 64 * (A.card : ℝ) ≤ (B.card : ℝ) * (2:ℝ) ^ (2 * Real.sqrt (2 * Real.logb 2
        (max (2:ℝ) ((T : ℝ) / A.card)))) := by
  have hAc : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hq2 : (2:ℝ) ≤ max (2:ℝ) ((T : ℝ) / A.card) := le_max_left _ _
  have hTq : (T : ℝ) / A.card ≤ max (2:ℝ) ((T : ℝ) / A.card) := le_max_right _ _
  generalize max (2:ℝ) ((T : ℝ) / A.card) = q at hq2 hTq ⊢
  have hqpos : (0:ℝ) < q := by linarith
  have hℓ : 1 ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hqpos, Real.rpow_one]; exact hq2
  obtain ⟨k, m, hk1, hmk, hk4, hℓkm, hsum⟩ := xj (Real.logb 2 q) hℓ
  have hMpos : 1 ≤ (2 * 2 ^ m) ^ k := Nat.one_le_pow _ _ (by positivity)
  have hMexp : (((2 * 2 ^ m) ^ k : ℕ) : ℝ) = (2:ℝ) ^ k * ((2:ℝ) ^ m) ^ k := by
    push_cast; rw [mul_pow]
  have hMcast : (((2 * 2 ^ m) ^ k : ℕ) : ℝ) = (2:ℝ) ^ (((m:ℝ) + 1) * (k:ℝ)) := by
    have h : (((m:ℝ) + 1) * (k:ℝ)) = (((m + 1) * k : ℕ) : ℝ) := by push_cast; ring
    rw [h, Real.rpow_natCast, hMexp, pow_mul, pow_succ, mul_pow, mul_comm]
  have hqM : q ≤ (((2 * 2 ^ m) ^ k : ℕ) : ℝ) := by
    rw [hMcast]
    calc q = (2:ℝ) ^ (Real.logb 2 q) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hqpos).symm
      _ ≤ (2:ℝ) ^ (((m:ℝ) + 1) * (k:ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓkm
  have hN3 : xu A ≤ (2 * 2 ^ m) ^ k * A.card := by
    have h1 : (T : ℝ) ≤ (((2 * 2 ^ m) ^ k : ℕ) : ℝ) * A.card := by
      have h0 := hTq.trans hqM
      rwa [div_le_iff₀ hAc] at h0
    have h2 : T ≤ (2 * 2 ^ m) ^ k * A.card := by exact_mod_cast h1
    omega
  obtain ⟨S, hSsub, hSfree, hScard⟩ := hbs k m hk1 hmk hk4
  obtain ⟨B, hBA, hBfree, hBcard⟩ := za _ hMpos S hSsub hSfree A hN3
  refine ⟨B, hBA, hBfree, ?_⟩
  have hBc : (A.card : ℝ) * S.card ≤ 32 * (((2 * 2 ^ m) ^ k : ℕ) : ℝ) * B.card := by
    exact_mod_cast hBcard
  have hDk : (0:ℝ) < ((2:ℝ) ^ m) ^ k := by positivity
  have h3 : c₀ * (A.card : ℝ) * ((2:ℝ) ^ m) ^ k
      ≤ 32 * ((2:ℝ) ^ k * ((2:ℝ) ^ m) ^ 2) * B.card * ((2:ℝ) ^ m) ^ k := by
    calc c₀ * (A.card : ℝ) * ((2:ℝ) ^ m) ^ k = (c₀ * ((2:ℝ) ^ m) ^ k) * A.card := by ring
      _ ≤ ((S.card : ℝ) * ((2:ℝ) ^ m) ^ 2) * A.card :=
          mul_le_mul_of_nonneg_right hScard hAc.le
      _ = ((A.card : ℝ) * S.card) * ((2:ℝ) ^ m) ^ 2 := by ring
      _ ≤ (32 * (((2 * 2 ^ m) ^ k : ℕ) : ℝ) * B.card) * ((2:ℝ) ^ m) ^ 2 :=
          mul_le_mul_of_nonneg_right hBc (by positivity)
      _ = 32 * ((2:ℝ) ^ k * ((2:ℝ) ^ m) ^ 2) * B.card * ((2:ℝ) ^ m) ^ k := by
          rw [hMexp]; ring
  have h4 : c₀ * (A.card : ℝ) ≤ 32 * ((2:ℝ) ^ k * ((2:ℝ) ^ m) ^ 2) * B.card :=
    le_of_mul_le_mul_right h3 hDk
  have h5 : (2:ℝ) ^ k * ((2:ℝ) ^ m) ^ 2
      ≤ 2 * (2:ℝ) ^ (2 * Real.sqrt (2 * Real.logb 2 q)) := by
    have e1 : (2:ℝ) ^ k * ((2:ℝ) ^ m) ^ 2 = (2:ℝ) ^ ((k:ℝ) + 2 * (m:ℝ)) := by
      have h : ((k:ℝ) + 2 * (m:ℝ)) = ((k + m * 2 : ℕ) : ℝ) := by push_cast; ring
      rw [h, Real.rpow_natCast, pow_add, pow_mul]
    rw [e1]
    calc (2:ℝ) ^ ((k:ℝ) + 2 * (m:ℝ))
        ≤ (2:ℝ) ^ (2 * Real.sqrt (2 * Real.logb 2 q) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum
      _ = 2 * (2:ℝ) ^ (2 * Real.sqrt (2 * Real.logb 2 q)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hBnn : (0:ℝ) ≤ B.card := Nat.cast_nonneg _
  have h6 : 32 * ((2:ℝ) ^ k * ((2:ℝ) ^ m) ^ 2) * B.card
      ≤ 32 * (2 * (2:ℝ) ^ (2 * Real.sqrt (2 * Real.logb 2 q))) * B.card :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by norm_num)) hBnn
  have h7 := h4.trans h6
  linarith

lemma zz : ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, A.Nonempty →
    ∃ B : Finset ℕ, B ⊆ A ∧ ThreeAPFree (B : Set ℕ) ∧
      c * (A.card : ℝ) ≤ (B.card : ℝ) * (2:ℝ) ^ (2 * Real.sqrt (2 * Real.logb 2
        (max (2:ℝ) ((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ) / A.card)))) := by
  obtain ⟨c₀, hc₀, hbs⟩ := zc
  refine ⟨c₀ / 64, by positivity, ?_⟩
  intro A hA
  exact xl c₀ hbs A hA _ (xk A)

end PC

/-- A progression-free subset of `[1, n]` has at most `r 3 n` elements (bridge from Mathlib's
`ThreeAPFree` to the project's extremal number, through `free_of_noAP` and `card_le_maxCard` of
the merged reductions R2.H1.R1 and R2). -/
theorem zl (n : ℕ) (B : Finset ℕ) (hB : B ⊆ Icc 1 n)
    (hfree : ThreeAPFree (B : Set ℕ)) : B.card ≤ Erdos142.r 3 n := by
  have hf : ((B : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num)
    rintro ⟨a, d, hd, hmem⟩
    have h0 := hmem 0 (by norm_num)
    have h1 := hmem 1 (by norm_num)
    have h2 := hmem 2 (by norm_num)
    have := hfree (mem_coe.2 h0) (mem_coe.2 h1) (mem_coe.2 h2) (by ring)
    omega
  exact OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hB hf

/-- The extremal number of `[1, n]` is at most `n`. -/
theorem xr (k n : ℕ) : Erdos142.r k n ≤ n := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine csSup_le' ?_
  rintro x ⟨S, hS, -, rfl⟩
  calc S.card ≤ (Icc 1 n).card := card_le_card hS
    _ = n := by simp

section Target

open Erdos142 Filter Real

/-- The target: the text of `H2` of the pending reduction, verbatim. -/
theorem main : ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 0 < n → ∀ A : Finset ℕ, A.Nonempty →
    A ⊆ Icc 1 n → ∀ α : ℝ, 0 ≤ α →
    (max (2:ℝ) (((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)) / A.card)) ≤ (2:ℝ)^(α*(logb 2 (1/((r 3 n : ℝ)/n)))^2) →
    (A.card : ℝ) ≤ L*n*(((r 3 n : ℝ)/n))^(1-2*sqrt (2*α)) := by
  obtain ⟨c, hc, hcore⟩ := zz
  refine ⟨1 / c, by positivity, ?_⟩
  intro n hn A hA hAn α hα hq
  obtain ⟨B, hBA, hBfree, hB⟩ := hcore A hA
  have hBr : (B.card : ℝ) ≤ (r 3 n : ℝ) := by
    exact_mod_cast zl n B (hBA.trans hAn) hBfree
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hAc : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hpowpos : ∀ x : ℝ, (0:ℝ) < (2:ℝ) ^ x := fun x => Real.rpow_pos_of_pos (by norm_num) x
  have hBpos : (0:ℝ) < B.card := by
    by_contra h
    have h0 : (B.card : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hB
    have := mul_pos hc hAc
    linarith
  have hrpos : (0:ℝ) < (r 3 n : ℝ) := lt_of_lt_of_le hBpos hBr
  have hrn : (r 3 n : ℝ) ≤ n := by exact_mod_cast xr 3 n
  have hρ : (0:ℝ) < (r 3 n : ℝ) / n := div_pos hrpos hn'
  have hρ1 : (r 3 n : ℝ) / n ≤ 1 := (div_le_one hn').2 hrn
  have hinv : (1:ℝ) ≤ 1 / ((r 3 n : ℝ) / n) := by
    rw [le_div_iff₀ hρ]; linarith
  have hΛ : 0 ≤ logb 2 (1 / ((r 3 n : ℝ) / n)) := Real.logb_nonneg (by norm_num) hinv
  have hqpos : (0:ℝ) < max (2:ℝ) (((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)) / A.card) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hℓ : logb 2 (max (2:ℝ) (((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)) / A.card))
      ≤ α * (logb 2 (1 / ((r 3 n : ℝ) / n))) ^ 2 :=
    (Real.logb_le_iff_le_rpow (by norm_num) hqpos).2 hq
  have hsq : sqrt (2 * logb 2 (max (2:ℝ) (((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)) / A.card)))
      ≤ sqrt (2 * α) * logb 2 (1 / ((r 3 n : ℝ) / n)) := by
    calc sqrt (2 * logb 2 (max (2:ℝ) (((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)) / A.card)))
        ≤ sqrt ((2 * α) * (logb 2 (1 / ((r 3 n : ℝ) / n))) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hℓ])
      _ = sqrt (2 * α) * logb 2 (1 / ((r 3 n : ℝ) / n)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hΛ]
  have hpow : (2:ℝ) ^ (2 * sqrt (2 * logb 2 (max (2:ℝ) (((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)) / A.card))))
      ≤ ((r 3 n : ℝ) / n) ^ (-(2 * sqrt (2 * α))) := by
    calc (2:ℝ) ^ (2 * sqrt (2 * logb 2 (max (2:ℝ) (((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)) / A.card))))
        ≤ (2:ℝ) ^ (logb 2 (1 / ((r 3 n : ℝ) / n)) * (2 * sqrt (2 * α))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [hsq])
      _ = (1 / ((r 3 n : ℝ) / n)) ^ (2 * sqrt (2 * α)) := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
            (by positivity)]
      _ = ((r 3 n : ℝ) / n) ^ (-(2 * sqrt (2 * α))) := by
          rw [one_div, Real.inv_rpow hρ.le, Real.rpow_neg hρ.le]
  have hsplit : ((r 3 n : ℝ) / n) ^ (1 - 2 * sqrt (2 * α))
      = ((r 3 n : ℝ) / n) * ((r 3 n : ℝ) / n) ^ (-(2 * sqrt (2 * α))) := by
    rw [sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_one]
  have hfin : c * (A.card : ℝ) ≤ n * ((r 3 n : ℝ) / n) ^ (1 - 2 * sqrt (2 * α)) := by
    calc c * (A.card : ℝ) ≤ (B.card : ℝ) * (2:ℝ) ^ (2 * sqrt (2 * logb 2 (max (2:ℝ) (((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)) / A.card)))) := hB
      _ ≤ (r 3 n : ℝ) * ((r 3 n : ℝ) / n) ^ (-(2 * sqrt (2 * α))) :=
          mul_le_mul hBr hpow (hpowpos _).le hrpos.le
      _ = n * ((r 3 n : ℝ) / n) ^ (1 - 2 * sqrt (2 * α)) := by
          rw [hsplit]; field_simp
  calc (A.card : ℝ) = 1 / c * (c * (A.card : ℝ)) := by field_simp
    _ ≤ 1 / c * (n * ((r 3 n : ℝ) / n) ^ (1 - 2 * sqrt (2 * α))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 1 / c * n * ((r 3 n : ℝ) / n) ^ (1 - 2 * sqrt (2 * α)) := by ring

end Target

end OMA.BehrendRel

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4.H2 := OMA.BehrendRel.main
