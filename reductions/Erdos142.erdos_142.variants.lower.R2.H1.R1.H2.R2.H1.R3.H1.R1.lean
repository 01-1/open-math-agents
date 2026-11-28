import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
At a first crossing write x = n / r₃(n). Separate the quantitative
three-term density input from a purely multicolor Ramsey problem.
Suppose a coloring avoiding four-term progressions with q colors can
be converted to a three-term-progression-free cover with t colors,
where t^σ ≤ D q and σ > 1/2. The covering inequality gives x ≤ t.
Translates of a four-term extremizer supply the starting coloring of
cost q r₄(n) ≤ 3 n (1 + log n). Quantitative Roth bounds absorb the
covering loss into x^η for any η > 0, preserving an exponent above 1/2.

The finite translate-cover argument below is taken from Pixelstorm44,
Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2, commit 6a62abd9.
The Ramsey comparison is an open hypothesis. The lemmas after main prove
it with constant one on a quasipolynomial range of lengths. They also
construct a cover by splitting arbitrary color classes by binary digits.
The later lemmas also give a bound at any interval length using the common
differences of monochromatic triples through each point. Only the subset
with many such differences needs a further coloring argument.
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1

open Erdos142 Real

/-- A standard quantitative Roth consequence, weaker than stretched exponential
decay. It suffices at every fixed positive exponent, however small. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
    (1 + log (n : ℝ)) * ((r 3 n : ℝ) / n) ^ η ≤ K

/-- Subquadratic comparison of multicolor van der Waerden numbers in coloring
form. The three-term cover can be recolored by choosing one set per point. -/
def H2 : Prop :=
  ∃ σ D : ℝ, 1 / 2 < σ ∧ 0 < D ∧ ∀ n q : ℕ, 2 ≤ n → ∀ f : ℕ → ℕ,
    (∀ x ∈ Finset.Icc 1 n, f x < q) →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a+i*d ∈ Finset.Icc 1 n ∧ f (a+i*d) = f a) →
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ,
      Finset.Icc 1 n ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t : ℝ) ^ σ ≤ D * q

theorem popularShift : ∀ N : ℕ, 2 ≤ N → ∀ A U : Finset ℕ, A ⊆ Finset.Icc 1 N → U ⊆ Finset.Icc 1 N →
    ∃ s t : ℕ, ∃ V ⊆ U, (V.card : ℝ) ≤ (1 - (A.card : ℝ)/(2*N)) * U.card ∧
      ∀ x ∈ U, x ∉ V → ∃ y ∈ A, x+s = y+t := by
  classical
  intro N hN A U hA hU
  let P := U ×ˢ A
  let D := Finset.range (2*N)
  let diff (z : ℕ × ℕ) := z.1 + N - z.2
  let fiber (j : ℕ) := P.filter fun z => diff z = j
  have hxy {z : ℕ × ℕ} (hz : z ∈ P) :
      (1 ≤ z.1 ∧ z.1 ≤ N) ∧ 1 ≤ z.2 ∧ z.2 ≤ N :=
    ⟨Finset.mem_Icc.mp (hU (Finset.mem_product.mp hz).1),
     Finset.mem_Icc.mp (hA (Finset.mem_product.mp hz).2)⟩
  have hmap : (P : Set (ℕ × ℕ)).MapsTo diff D := by
    intro z hz
    have hh := hxy hz
    apply Finset.mem_range.mpr
    dsimp [diff]
    omega
  obtain ⟨j,hj,hmax⟩ := D.exists_max_image (fun i => (fiber i).card)
    (show D.Nonempty from ⟨0, Finset.mem_range.mpr (by omega)⟩)
  have hmass : U.card*A.card ≤ (2*N)*(fiber j).card := by
    calc
      U.card*A.card = P.card := (Finset.card_product U A).symm
      _ = ∑ i ∈ D, (fiber i).card := Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _i ∈ D, (fiber j).card := Finset.sum_le_sum hmax
      _ = _ := by simp [D]
  let E := (fiber j).image Prod.fst
  have heq {z : ℕ × ℕ} (hz : z ∈ fiber j) : z.1+N = z.2+j := by
    obtain ⟨hzP,hj'⟩ := Finset.mem_filter.mp hz
    have hh := hxy hzP
    change z.1+N-z.2 = j at hj'
    omega
  have hcard : E.card = (fiber j).card := by
    apply Finset.card_image_of_injOn
    intro z hz w hw h
    apply Prod.ext h
    have h1 := heq hz
    have h2 := heq hw
    change z.1 = w.1 at h
    omega
  have hEU : E ⊆ U := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  refine ⟨N,j,U \ E,Finset.sdiff_subset,?_,?_⟩
  · have hNpos : 0 < (2*(N:ℝ)) := by exact_mod_cast (show 0 < 2*N by omega)
    have hm : (U.card:ℝ)*A.card ≤ (2*(N:ℝ))*E.card := by rw [hcard]; exact_mod_cast hmass
    have hfrac : (A.card:ℝ)/(2*N)*U.card ≤ E.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
      nlinarith only [hm]
    rw [Finset.card_sdiff_of_subset hEU, Nat.cast_sub (Finset.card_mono hEU)]
    linarith
  · intro x hx hn
    have hxE : x ∈ E := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hx,h⟩)
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hxE
    exact ⟨z.2,(Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2,heq hz⟩

/-- After m shifts, the uncovered portion decreases exponentially. -/
private theorem iterateCover {N : ℕ} (hN : 2 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (m : ℕ) :
    ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ,
      (U.card : ℝ) ≤ N * exp (-((A.card : ℝ)/(2*N)) * m) ∧
      ∀ x ∈ Finset.Icc 1 N, x ∉ U → ∃ i < m, ∃ y ∈ A, x+s i = y+t i := by
  let p : ℝ := (A.card : ℝ)/(2*N)
  change ∃ U ⊆ Finset.Icc 1 N, ∃ s t : ℕ → ℕ, (U.card : ℝ) ≤ N * exp (-p * m) ∧ _
  induction m with
  | zero =>
    refine ⟨_, Finset.Subset.rfl, fun _ => 0, fun _ => 0, ?_, ?_⟩
    · simp [Nat.card_Icc]
    · intro x hx hn
      exact (hn hx).elim
  | succ m ih =>
    obtain ⟨U, hU, s, t, hcount, hcovered⟩ := ih
    obtain ⟨u, v, V, hVU, hV, hnew⟩ := popularShift N hN A U hA hU
    refine ⟨V, hVU.trans hU, Function.update s m u, Function.update t m v, ?_, ?_⟩
    · calc
        (V.card : ℝ) ≤ (1-p) * U.card := hV
        _ ≤ exp (-p) * U.card := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith [Real.add_one_le_exp (-p)]
        _ ≤ exp (-p) * (N * exp (-p * m)) :=
          mul_le_mul_of_nonneg_left hcount (exp_pos _).le
        _ = N * exp (-p * (m+1 : ℕ)) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
          ring
    · intro x hx hxV
      by_cases hxU : x ∈ U
      · obtain ⟨y, hy, hxy⟩ := hnew x hxU hxV
        exact ⟨m, by omega, y, hy, by simpa using hxy⟩
      · obtain ⟨i, hi, y, hy, hxy⟩ := hcovered x hx hxU
        exact ⟨i, by omega, y, hy, by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using hxy⟩

/-- An extremal set supplies a cover of cost at most 3N(1+log N)/|A|. -/
private theorem cover {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (ha : 0 < A.card) :
    ∃ q : ℕ, ∃ s t : ℕ → ℕ,
      (q : ℝ)*A.card ≤ 3*N*(1+log N) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ i < q, ∃ y ∈ A, x+s i = y+t i := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hAr : (0:ℝ) < A.card := by exact_mod_cast ha
  have hAN : (A.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 N)
  have hlog : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  let p : ℝ := A.card/(2*(N:ℝ))
  have hp : 0 < p := by dsimp [p]; positivity
  let z : ℝ := (1+log N)/p
  let q := ⌈z⌉₊
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hlo : 1+log N ≤ (q:ℝ)*p := (div_le_iff₀ hp).mp (Nat.le_ceil z)
  have hhi : (q:ℝ) < z+1 := Nat.ceil_lt_add_one hz
  obtain ⟨U, _, s, t, hcnt, hc⟩ := iterateCover hN hA q
  have hlt : (U.card : ℝ) < 1 := by
    calc
      (U.card : ℝ) ≤ N * exp (-p*q) := hcnt
      _ < N * exp (-log N) := by
        apply mul_lt_mul_of_pos_left _ hNr
        apply exp_lt_exp.mpr
        linarith [mul_comm (q:ℝ) p]
      _ = 1 := by rw [exp_neg, exp_log hNr]; exact mul_inv_cancel₀ hNr.ne'
  have hzero : U.card = 0 := by
    have : U.card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨q, s, t, ?_, fun x hx => hc x hx (by simp [Finset.card_eq_zero.mp hzero])⟩
  have heq : z*(A.card:ℝ) = (1+log N)*(2*N) := by dsimp [z,p]; field_simp
  have h := mul_le_mul_of_nonneg_right hhi.le hAr.le
  rw [add_mul, heq, one_mul] at h
  nlinarith [mul_nonneg hNr.le hlog]

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

/-- The natural-number supremum defining the extremal cardinality is attained. -/
lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩



private theorem card_le_extremal {k n : ℕ} {B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 n) (hf : (B : Set ℕ).IsAPOfLengthFree k) : B.card ≤ r k n := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨B, hB, hf, rfl⟩
  refine ⟨n, ?_⟩
  rintro j ⟨T, hT, -, rfl⟩
  exact (Finset.card_mono hT).trans_eq (Nat.card_Icc 1 n)

private theorem colored_extremizer {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (hpos : 0 < A.card) :
    ∃ (q : ℕ) (f : ℕ → ℕ), (q : ℝ)*A.card ≤ 3*N*(1+log N) ∧
      (∀ x ∈ Finset.Icc 1 N, f x < q) ∧
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Finset.Icc 1 N ∧ f (a+i*d) = f a := by
  classical
  obtain ⟨q,s,t,hcost,hcover⟩ := cover hN hA hpos
  let f (x : ℕ) := if hx : x ∈ Finset.Icc 1 N then (hcover x hx).choose else 0
  have hcol x (hx : x ∈ Finset.Icc 1 N) :
      f x < q ∧ ∃ y ∈ A, x+s (f x) = y+t (f x) := by
    simpa only [f, dif_pos hx] using (hcover x hx).choose_spec
  have hproper : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a+i*d ∈ Finset.Icc 1 N ∧ f (a+i*d) = f a := by
    rintro ⟨a,d,hd,hm⟩
    have haI : a ∈ Finset.Icc 1 N := by simpa using (hm 0 (by omega)).1
    obtain ⟨b,_,hb⟩ := (hcol a haI).2
    apply no_positive_step (by omega : 1 < 4) hfree
    refine ⟨b,d,hd,?_⟩
    intro i hi
    obtain ⟨y,hy,hyEq⟩ := (hcol _ (hm i hi).1).2
    rw [(hm i hi).2] at hyEq
    have : b+i*d = y := by omega
    simpa [this] using hy

  exact ⟨q,f,hcost,fun x hx => (hcol x hx).1,hproper⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3.H1 := by
  classical
  intro roth ramsey
  obtain ⟨σ,D,hσ,hD,convertColors⟩ := ramsey
  let η := (σ - 1/2)/2
  have hη : 0 < η := by dsimp [η]; linarith
  have hgap : 1/2 < σ-η := by dsimp [η]; linarith
  obtain ⟨K,hK,hlog⟩ := roth η hη
  refine ⟨σ-η, 3*D*K+1, hgap, by positivity, ?_⟩
  intro m n hn hit _
  obtain ⟨A,hA,hfree,hsize⟩ := extremizer (by decide : 1 < 4) n
  rw [← hsize]
  have hpow : 0 < (2:ℝ)^m := by positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h3 : 0 < r 3 n := by
    by_contra! h
    have : r 3 n = 0 := by omega
    rw [this, mul_zero] at hit
    omega
  have hprod : (2:ℝ)^m * r 3 n = n := by exact_mod_cast hit
  have hunit : (r 3 n : ℝ)/n = 1/(2:ℝ)^m := by
    rw [div_eq_div_iff hn'.ne' hpow.ne']; linarith [mul_comm ((2:ℝ)^m) (r 3 n : ℝ)]
  by_cases hN : 2 ≤ n
  · by_cases ha : A.card = 0
    · rw [ha, Nat.cast_zero]; positivity
    obtain ⟨q,f,hcost,hq,hproper⟩ := colored_extremizer hN hA hfree (Nat.pos_of_ne_zero ha)
    obtain ⟨t,B,hcover,hB,hcompare⟩ := convertColors n q hN f hq hproper
    have htotal : n ≤ t * r 3 n := calc
      n = (Finset.Icc 1 n).card := (Nat.card_Icc 1 n).symm
      _ ≤ (Finset.univ.biUnion B).card := Finset.card_mono hcover
      _ ≤ ∑ i, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin t, r 3 n := Finset.sum_le_sum fun i _ => card_le_extremal (hB i).1 (hB i).2
      _ = _ := by simp
    have scaled : 2^m * r 3 n ≤ t * r 3 n := hit.trans_le htotal
    have hxt : (2:ℝ)^m ≤ t := by exact_mod_cast (Nat.le_of_mul_le_mul_right scaled h3)
    have hpower := (Real.rpow_le_rpow hpow.le hxt (by linarith : 0 ≤ σ)).trans hcompare
    have hl := hlog n hN
    rw [hunit, one_div, Real.inv_rpow hpow.le, ← div_eq_mul_inv] at hl
    have hxη : 0 < ((2:ℝ)^m)^η := Real.rpow_pos_of_pos hpow _
    have hxσ : 0 < ((2:ℝ)^m)^σ := Real.rpow_pos_of_pos hpow _
    have hb : ((2:ℝ)^m)^σ * A.card ≤ (3*D*K*n) * ((2:ℝ)^m)^η := calc
      _ ≤ (D*q)*A.card := mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg _)
      _ = D*((q:ℝ)*A.card) := by ring
      _ ≤ D*(3*n*(1+log n)) := mul_le_mul_of_nonneg_left hcost hD.le
      _ ≤ D*(3*n*(K*((2:ℝ)^m)^η)) := by gcongr; exact (div_le_iff₀ hxη).mp hl
      _ = _ := by ring
    have bound : (A.card:ℝ) ≤ (3*D*K*n) * ((1:ℝ)/2^m)^(σ-η) := by
      rw [one_div, Real.inv_rpow hpow.le, Real.rpow_sub hpow, inv_div]
      rw [← mul_div_assoc, le_div_iff₀ hxσ, mul_comm (A.card:ℝ)]
      exact hb
    calc
      (A.card:ℝ) ≤ _ := bound
      _ ≤ _ := by gcongr; linarith
  · have hn1 : n=1 := by omega
    subst n
    have hm0 : m=0 := by
      by_contra! h
      have htwo : 2 ≤ 2^m := by cases m <;> simp_all [pow_succ]
      nlinarith
    subst m
    have hs := (Finset.card_mono hA).trans_eq (Nat.card_Icc 1 1)
    have hs' : (A.card:ℝ) ≤ 1 := by exact_mod_cast hs
    simp only [pow_zero, div_one, Real.one_rpow, Nat.cast_one, mul_one]
    nlinarith [mul_pos hD hK]


open Finset

private theorem free_of_three {A : Finset ℕ} (h : ThreeAPFree (A : Set ℕ)) :
    (A : Set ℕ).IsAPOfLengthFree 3 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a,d,hd,mem⟩
  have h₀ : a ∈ A := by simpa using mem 0 (by decide)
  have h₁ : a+d ∈ A := by simpa using mem 1 (by decide)
  have h₂ := mem 2 (by decide)
  have := h h₀ h₁ h₂ (by omega)
  omega

/-- An explicit palette. Each base-(2b-1) digit is split into a high bit and
a remainder below b. The high bits and the squared norm of the remainders
determine a translated progression-free sphere. -/
theorem sphere_cover (k b n : ℕ) (hb : 2 ≤ b) (hn : n ≤ (2*b-1)^k) :
    ∃ B : Fin (2^k * (k*(b-1)^2 + 1)) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let R := 2*b-1
  let Colors := (Fin k → Fin 2) × Fin (k*(b-1)^2+1)
  let offset (u : Fin k → Fin 2) := 1 + Behrend.map R (fun i => (u i : ℕ)*b)
  let shell (w : ℕ) := (Behrend.sphere k b w).image (Behrend.map R)
  let cells (c : Colors) := (Icc 1 n).filter (fun x => ∃ y ∈ shell c.2, x = offset c.1 + y)
  have covers x (hx : x ∈ Icc 1 n) : ∃ c, x ∈ cells c := by
    obtain ⟨hx₁,hxn⟩ := mem_Icc.mp hx
    let v : Fin (R^k) := ⟨x-1,by dsimp [R]; omega⟩
    let digits := finFunctionFinEquiv.symm v
    let u (i : Fin k) : Fin 2 := ⟨(digits i : ℕ)/b, by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2
      have h := (digits i).isLt
      change (digits i : ℕ) < 2*b-1 at h
      omega⟩
    let low (i : Fin k) : ℕ := digits i % b
    have lowBox : low ∈ Behrend.box k b := Behrend.mem_box.2 (fun i => Nat.mod_lt _ (by omega))
    let w := ∑ i, low i ^ 2
    let c : Colors := (u, ⟨w, Nat.lt_succ_of_le (Behrend.sum_sq_le_of_mem_box lowBox)⟩)
    refine ⟨c,mem_filter.mpr ⟨hx, Behrend.map R low, ?_, ?_⟩⟩
    · exact mem_image.mpr ⟨low,mem_filter.mpr ⟨lowBox,rfl⟩,rfl⟩
    · have repr : Behrend.map R (fun i => (digits i : ℕ)) = x-1 := by
        change (∑ i, (digits i : ℕ)*R^(i:ℕ)) = v.val
        rw [← finFunctionFinEquiv_apply, Equiv.apply_symm_apply]
      have split : (fun i => (digits i : ℕ)) = (fun i => (u i : ℕ)*b) + low := by
        funext i
        exact (Nat.div_add_mod' _ _).symm
      rw [split, map_add] at repr
      change x = (1 + Behrend.map R (fun i => (u i : ℕ)*b)) + Behrend.map R low
      omega
  have proper (c : Colors) : ThreeAPFree ((cells c : Finset ℕ) : Set ℕ) := by
    intro x hx y hy z hz eq
    obtain ⟨x',hx',ex⟩ := (mem_filter.mp hx).2
    obtain ⟨y',hy',ey⟩ := (mem_filter.mp hy).2
    obtain ⟨z',hz',ez⟩ := (mem_filter.mp hz).2
    have H : ThreeAPFree ((shell c.2 : Finset ℕ) : Set ℕ) := Behrend.threeAPFree_image_sphere
    have := H hx' hy' hz' (by omega)
    omega
  let e := Fintype.equivFinOfCardEq (α := Colors)
    (show Fintype.card Colors = 2^k * (k*(b-1)^2+1) by simp [Colors])
  refine ⟨fun i => cells (e.symm i), ?_, fun i => ⟨filter_subset _ _,free_of_three (proper _)⟩⟩
  intro x hx
  obtain ⟨c,hc⟩ := covers x hx
  exact mem_biUnion.mpr ⟨e c,mem_univ _,by simpa using hc⟩

private theorem two_d_le_pow (d : ℕ) (hd : 0 < d) : 2*d ≤ 2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d=0
    · subst d; decide
    have := ih (by omega)
    rw [pow_succ]
    omega

/-- Uniform, unconditional part of H2. The real exponent 3/5 is strictly
above 1/2, and the multiplicative constant here is one. -/
theorem short_range {d q n : ℕ} (hd : 0 < d) (hq : 2^(3*d) ≤ q)
    (hn : n ≤ 2^(2*d^2)) :
    ∃ t : ℕ, (∃ B : Fin (t) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧ (t:ℝ)^(3/5:ℝ) ≤ q := by
  let b := 2^d
  have hb : 2 ≤ b := (two_d_le_pow d hd).trans' (by omega)
  have hn' : n ≤ (2*b-1)^(2*d) := calc
    n ≤ 2^(2*d^2) := hn
    _ = b^(2*d) := by dsimp [b]; rw [← pow_mul]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  let t := 2^(2*d) * ((2*d)*(b-1)^2+1)
  have hr : (2*d)*(b-1)^2+1 ≤ (2*d)*b^2 := by
    have hlt : (b-1)^2 < b^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 2*d by omega)
    omega
  have ht : t ≤ 2^(5*d) := calc
    t ≤ 2^(2*d) * ((2*d)*b^2) := Nat.mul_le_mul_left _ hr
    _ ≤ 2^(2*d) * (b*b^2) := by gcongr; exact two_d_le_pow d hd
    _ = _ := by dsimp [b]; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  refine ⟨t,sphere_cover _ _ _ hb hn',?_⟩
  have ht' : (t:ℝ) ≤ (2:ℝ)^(5*d) := by exact_mod_cast ht
  calc
    (t:ℝ)^(3/5:ℝ) ≤ ((2:ℝ)^(5*d))^(3/5:ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) ht' (by norm_num)
    _ = (2:ℝ)^(3*d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast]
      push_cast; congr 1; ring
    _ ≤ q := by exact_mod_cast hq


/-- Splitting each original color class by successive binary digits gives a
cover. Add the child costs when a progression meets both. Otherwise the
children can share labels, so only the larger cost is needed. -/
theorem residue_tree_cover (n q : ℕ) (f : ℕ → ℕ) (bound : ∀ x ∈ Icc 1 n, f x < q)
    (depth : Fin q → ℕ) :
  let bitPart (A : Finset ℕ) (j : ℕ) (bit : Bool) :=
    A.filter (fun x => x.testBit j = bit)
  let crosses (A : Finset ℕ) (j : ℕ) := decide (∃ x : A, ∃ y : A, ∃ z : A,
    x.val+z.val = y.val+y.val ∧
    ¬ (x.val.testBit j = y.val.testBit j ∧ z.val.testBit j = y.val.testBit j))
  let treeCost : ℕ → ℕ → Finset ℕ → ℕ := Nat.rec (fun _ A => A.card)
    (fun _ child j A =>
      let l := child (j+1) (bitPart A j false)
      let r := child (j+1) (bitPart A j true)
      if crosses A j then l+r else max l r)
  ∃ B : Fin ((∑ i : Fin q, treeCost (depth i) 0 ((Icc 1 n).filter (fun x => f x = i.val)))) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  intro bitPart crosses treeCost
  classical
  let HasPalette (A : Finset ℕ) (t : ℕ) : Prop :=
    ∃ f : ℕ → ℕ, (∀ x ∈ A, f x < t) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → f x = f y → f z = f y → x = y
  have singletonPalette (A : Finset ℕ) : HasPalette A A.card := by
    classical
    let e := Fintype.equivFinOfCardEq (α := ↥A) (n := A.card) (by simp)
    let f (x : ℕ) := if hx : x ∈ A then (e ⟨x,hx⟩).val else 0
    refine ⟨f,fun x hx => by simp [f,hx],?_⟩
    intro x hx y hy z _ _ h _
    have he : e ⟨x,hx⟩ = e ⟨y,hy⟩ := Fin.ext (by simpa [f,hx,hy] using h)
    exact congrArg Subtype.val (e.injective he)
  have tree_palette (h j : ℕ) (A : Finset ℕ) : HasPalette A (treeCost h j A) := by
    induction h generalizing A j with
    | zero => exact singletonPalette A
    | succ h ih =>
      let L := bitPart A j false
      let R := bitPart A j true
      let l := treeCost h (j+1) L
      let r := treeCost h (j+1) R
      obtain ⟨fl,bl,pl⟩ := ih (j+1) L
      obtain ⟨fr,br,pr⟩ := ih (j+1) R
      let offset := if crosses A j then l else 0
      let f (x : ℕ) := if x.testBit j then offset + fr x else fl x
      have leftMem {x} (hx : x ∈ A) (e : x.testBit j = false) : x ∈ L := mem_filter.mpr ⟨hx,e⟩
      have rightMem {x} (hx : x ∈ A) (e : x.testBit j = true) : x ∈ R := mem_filter.mpr ⟨hx,e⟩
      have bound x (hx : x ∈ A) : f x < treeCost (h+1) j A := by
        change f x < (if crosses A j then l+r else max l r)
        cases e : x.testBit j with
        | false =>
          have b : fl x < l := bl _ (leftMem hx e)
          simp only [f,e,Bool.false_eq_true,if_false]
          cases crosses A j <;> simp <;> omega
        | true =>
          have b : fr x < r := br _ (rightMem hx e)
          simp only [f,e,if_true,offset]
          cases crosses A j <;> simp <;> omega
      refine ⟨f,bound,?_⟩
      intro x hx y hy z hz eq xy zy
      have sameAtCut {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (equal : f u = f v)
          (cut : crosses A j = true) : u.testBit j = v.testBit j := by
        cases eu : u.testBit j <;> cases ev : v.testBit j <;> try rfl
        · have b : fl u < l := bl _ (leftMem hu eu)
          simp [f,offset,eu,ev,cut] at equal
          omega
        · have b : fl v < l := bl _ (leftMem hv ev)
          simp [f,offset,eu,ev,cut] at equal
          omega
      have sides : x.testBit j = y.testBit j ∧ z.testBit j = y.testBit j := by
        by_contra different
        have cut : crosses A j = true := decide_eq_true
          ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,eq,different⟩
        exact different ⟨sameAtCut hx hy xy cut,sameAtCut hz hy zy cut⟩
      cases ey : y.testBit j with
      | false =>
        have ex := sides.1.trans ey
        have ez := sides.2.trans ey
        exact pl x (leftMem hx ex) y (leftMem hy ey) z (leftMem hz ez) eq
          (by simpa [f,ex,ey] using xy) (by simpa [f,ez,ey] using zy)
      | true =>
        have ex := sides.1.trans ey
        have ez := sides.2.trans ey
        exact pr x (rightMem hx ex) y (rightMem hy ey) z (rightMem hz ez) eq
          (by simpa [f,ex,ey] using xy) (by simpa [f,ez,ey] using zy)
  let paletteCost (n q : ℕ) (f : ℕ → ℕ) (depth : Fin q → ℕ) :=
    (∑ i : Fin q, treeCost (depth i) 0 ((Icc 1 n).filter (fun x => f x = i.val)))
  let A (i : Fin q) := (Icc 1 n).filter (fun x => f x = i.val)
  let size (i : Fin q) := treeCost (depth i) 0 (A i)
  choose col valid proper using (fun i : Fin q => tree_palette (depth i) 0 (A i))
  let C := (i : Fin q) × Fin (size i)
  let e := Fintype.equivFinOfCardEq (α := C) (n := paletteCost n q f depth)
    (by simp [C,size,A,paletteCost,Fintype.card_sigma])
  let cell (c : C) := (A c.1).filter (fun x => col c.1 x = c.2.val)
  refine ⟨fun i => cell (e.symm i),?_,?_⟩
  · intro x hx
    let i : Fin q := ⟨f x,bound x hx⟩
    have hi : x ∈ A i := mem_filter.mpr ⟨hx,rfl⟩
    let c : C := ⟨i,⟨col i x,valid i x hi⟩⟩
    exact mem_biUnion.mpr ⟨e c,mem_univ _,by simpa [cell,c] using
      (show x ∈ cell c from mem_filter.mpr ⟨hi,rfl⟩)⟩
  · intro i
    let c := e.symm i
    refine ⟨fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1,free_of_three ?_⟩
    intro x hx y hy z hz eq
    obtain ⟨hx',ex⟩ := mem_filter.mp (show x ∈ cell c from hx)
    obtain ⟨hy',ey⟩ := mem_filter.mp (show y ∈ cell c from hy)
    obtain ⟨hz',ez⟩ := mem_filter.mp (show z ∈ cell c from hz)
    exact proper c.1 x hx' y hy' z hz' eq (ex.trans ey.symm) (ez.trans ey.symm)


/-- The remaining coloring problem can be restricted to intervals outside
the digit range and colorings for which every tested residue tree exceeds
the stated budget. The supplied exponent may differ from 3/5. -/
theorem ramsey_of_remaining
    (hard : ∃ σ D : ℝ, 1/2 < σ ∧ 0 < D ∧ ∀ n q : ℕ, 2 ≤ n →
      (∀ k b : ℕ, 2 ≤ b →
        ((2^k * (k*(b-1)^2+1) : ℕ) : ℝ)^(3/5:ℝ) ≤ q → (2*b-1)^k < n) →
      ∀ f : ℕ → ℕ, (∀ x ∈ Icc 1 n, f x < q) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a) →
      (let bitPart (A : Finset ℕ) (j : ℕ) (bit : Bool) :=
          A.filter (fun x => x.testBit j = bit)
        let crosses (A : Finset ℕ) (j : ℕ) := decide (∃ x : A, ∃ y : A, ∃ z : A,
          x.val+z.val = y.val+y.val ∧
          ¬ (x.val.testBit j = y.val.testBit j ∧ z.val.testBit j = y.val.testBit j))
        let treeCost : ℕ → ℕ → Finset ℕ → ℕ := Nat.rec (fun _ A => A.card)
          (fun _ child j A =>
            let l := child (j+1) (bitPart A j false)
            let r := child (j+1) (bitPart A j true)
            if crosses A j then l+r else max l r)
        ∀ g : ℕ → ℕ, (∀ x ∈ Icc 1 n, g x < q) → ∀ depth : Fin q → ℕ,
        (q:ℝ) < (((∑ i : Fin q, treeCost (depth i) 0 ((Icc 1 n).filter (fun x => g x = i.val))) : ℕ) : ℝ)^(3/5:ℝ)) →
      ∃ t : ℕ, (∃ B : Fin (t) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧ (t:ℝ)^σ ≤ D*q) : H2 := by
  classical
  obtain ⟨σ,D,hσ,hD,hard⟩ := hard
  refine ⟨min σ (3/5),max D 1,lt_min hσ (by norm_num),lt_max_of_lt_left hD,?_⟩
  intro n q hn f bound proper
  have finish (t : ℕ) (cov : ∃ B : Fin (t) → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) {s C : ℝ} (hs : min σ (3/5) ≤ s)
      (hC : C ≤ max D 1) (price : (t:ℝ)^s ≤ C*q) :
      ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
        (∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        (t:ℝ)^(min σ (3/5)) ≤ max D 1*q := by
    obtain ⟨B,hB,good⟩ := cov
    obtain ⟨i,_,_⟩ := mem_biUnion.mp (hB (mem_Icc.mpr ⟨le_rfl,by omega⟩ : 1 ∈ Icc 1 n))
    have ht : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by have := i.isLt; omega)
    exact ⟨t,B,hB,good,(Real.rpow_le_rpow_of_exponent_le ht hs).trans
      (price.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg q)))⟩
  by_cases small : ∃ k b : ℕ, 2 ≤ b ∧
      ((2^k * (k*(b-1)^2+1) : ℕ) : ℝ)^(3/5:ℝ) ≤ q ∧ n ≤ (2*b-1)^k
  · obtain ⟨k,b,hb,hq,hn'⟩ := small
    exact finish _ (sphere_cover k b n hb hn') (min_le_right ..) (le_max_right ..)
      (by rw [one_mul]; exact hq)
  let bitPart (A : Finset ℕ) (j : ℕ) (bit : Bool) :=
    A.filter (fun x => x.testBit j = bit)
  let crosses (A : Finset ℕ) (j : ℕ) := decide (∃ x : A, ∃ y : A, ∃ z : A,
    x.val+z.val = y.val+y.val ∧
    ¬ (x.val.testBit j = y.val.testBit j ∧ z.val.testBit j = y.val.testBit j))
  let treeCost : ℕ → ℕ → Finset ℕ → ℕ := Nat.rec (fun _ A => A.card)
    (fun _ child j A =>
      let l := child (j+1) (bitPart A j false)
      let r := child (j+1) (bitPart A j true)
      if crosses A j then l+r else max l r)
  
  let cost (g : ℕ → ℕ) (depth : Fin q → ℕ) := (∑ i : Fin q, treeCost (depth i) 0 ((Icc 1 n).filter (fun x => g x = i.val)))
  by_cases cheap : ∃ g : ℕ → ℕ, (∀ x ∈ Icc 1 n, g x < q) ∧
      ∃ depth : Fin q → ℕ, (cost g depth : ℝ)^(3/5:ℝ) ≤ q
  · obtain ⟨g,hg,depth,hd⟩ := cheap
    exact finish (cost g depth) (residue_tree_cover n q g hg depth)
      (min_le_right ..) (le_max_right ..) (by rw [one_mul]; exact hd)
  have long k b (hb : 2 ≤ b) (hq : ((2^k * (k*(b-1)^2+1) : ℕ) : ℝ)^(3/5:ℝ) ≤ q) :
      (2*b-1)^k < n := lt_of_not_ge (fun h => small ⟨k,b,hb,hq,h⟩)
  obtain ⟨t,cov,ht⟩ := hard n q hn long f bound proper
    (fun g hg depth => lt_of_not_ge fun h => cheap ⟨g,hg,depth,h⟩)
  exact finish t cov (min_le_left ..) (le_max_left ..) ht

/-- The three-uniform case of the Wanless–Wood elementary counting bound
(arXiv:2008.00775, Theorem 2).
For each lost coloring, forget two equal colors on a monochromatic edge.
The third color determines both forgotten colors. -/
theorem color_triples {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (k : ℕ) (hk : 0 < k)
    (three : ∀ e ∈ E, e.card = 3)
    (degree : ∀ x : V, (E.filter (fun e => x ∈ e)).card ≤ k^2) :
    ∃ c : V → Fin (2*k), ∀ e ∈ E, ¬ ∃ a, ∀ v ∈ e, c v = a := by
  classical
  let C := Fin (2*k)
  let mono (e : Finset V) (c : V → C) := ∃ a, ∀ v ∈ e, c v = a
  let P (S : Finset V) := univ.filter (fun c : V → C => ∀ e ∈ E, e ⊆ S → ¬ mono e c)
  have memP {S : Finset V} {c : V → C} :
      c ∈ P S ↔ ∀ e ∈ E, e ⊆ S → ¬ mono e c := by simp [P]
  have subP {S T : Finset V} (h : T ⊆ S) : P S ⊆ P T :=
    fun _ hc => memP.mpr (fun e he heT => memP.mp hc e he (heT.trans h))
  have growth (S : Finset V) : ∀ x ∈ S, (P (S.erase x)).card ≤ 2*(P S).card := by
    induction S using Finset.strongInductionOn
    rename_i S ih
    intro x hx
    let T := S.erase x
    let I := E.filter (fun e => x ∈ e ∧ e ⊆ S)
    let bad (e : Finset V) := (P T).filter (mono e)
    have perEdge (e : Finset V) (he : e ∈ I) : (2*k^2)*(bad e).card ≤ (P T).card := by
      obtain ⟨hE,hxE,hS⟩ := mem_filter.mp he
      have hpair : (e.erase x).card = 2 := by rw [card_erase_of_mem hxE, three e hE]
      obtain ⟨y,z,hyz,hyzEq⟩ := card_eq_two.mp hpair
      have hy : y ∈ e.erase x := by rw [hyzEq]; simp
      have hz : z ∈ e.erase x := by rw [hyzEq]; simp
      obtain ⟨hyx,hye⟩ := mem_erase.mp hy
      obtain ⟨hzx,hze⟩ := mem_erase.mp hz
      have hyT : y ∈ T := mem_erase.mpr ⟨hyx,hS hye⟩
      let changeTwo (p : (V → C) × (C × C)) :=
        Function.update (Function.update p.1 x p.2.1) y p.2.2
      have unchanged (p : (V → C) × (C × C)) (v : V) (hvx : v ≠ x) (hvy : v ≠ y) :
          changeTwo p v = p.1 v := by simp [changeTwo, Function.update_of_ne, hvx, hvy]
      have maps : Set.MapsTo changeTwo ((bad e ×ˢ (univ : Finset (C × C))) : Finset _)
          (P (T.erase y)) := by
        intro p hp
        have hold := (mem_filter.mp (mem_product.mp hp).1).1
        apply memP.mpr
        intro edge hedge hsubset hm
        apply memP.mp hold edge hedge (hsubset.trans (erase_subset ..))
        obtain ⟨a,ha⟩ := hm
        refine ⟨a,fun v hv => ?_⟩
        obtain ⟨hvy,hvT⟩ := mem_erase.mp (hsubset hv)
        have hvx := (mem_erase.mp hvT).1
        rw [← unchanged p v hvx hvy]
        exact ha v hv
      have inj : Set.InjOn changeTwo ((bad e ×ˢ (univ : Finset (C × C))) : Finset _) := by
        intro p hp q hq heq
        obtain ⟨a,ha⟩ := (mem_filter.mp (mem_product.mp hp).1).2
        obtain ⟨b,hb⟩ := (mem_filter.mp (mem_product.mp hq).1).2
        have same : a = b := by
          simpa [unchanged p z hzx hyz.symm, unchanged q z hzx hyz.symm, ha z hze, hb z hze]
            using congrFun heq z
        apply Prod.ext
        · funext v
          by_cases vx : v = x
          · subst v; exact (ha x hxE).trans (same.trans (hb x hxE).symm)
          by_cases vy : v = y
          · subst v; exact (ha y hye).trans (same.trans (hb y hye).symm)
          simpa [unchanged p v vx vy, unchanged q v vx vy] using congrFun heq v
        · apply Prod.ext
          · simpa [changeTwo,Function.update_of_ne hyx.symm] using congrFun heq x
          · simpa [changeTwo] using congrFun heq y
      have count := card_le_card_of_injOn changeTwo maps inj
      have count' : (bad e).card * ((2*k)*(2*k)) ≤ (P (T.erase y)).card := by
        simpa [C] using count
      have shrink := ih T (erase_ssubset hx) y hyT
      nlinarith only [count',shrink]
    have lost : P T \ P S ⊆ I.biUnion bad := by
      intro c hc
      obtain ⟨hcT,hcS⟩ := mem_sdiff.mp hc
      have hnot := mt memP.mpr hcS
      push Not at hnot
      obtain ⟨e,he,hes,hm⟩ := hnot
      have hxe : x ∈ e := by
        by_contra h
        exact (memP.mp hcT e he (fun v hv => mem_erase.mpr
          ⟨fun hvx => h (hvx ▸ hv),hes hv⟩)) hm
      exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hxe,hes⟩,mem_filter.mpr ⟨hcT,hm⟩⟩
    have hi : I.card ≤ k^2 := (card_mono (show I ⊆ E.filter (fun e => x ∈ e) from
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)).trans (degree x)
    have mass : (2*k^2)*(P T \ P S).card ≤ k^2*(P T).card := calc
      _ ≤ (2*k^2) * ∑ e ∈ I, (bad e).card :=
        Nat.mul_le_mul_left _ ((card_mono lost).trans (card_biUnion_le ..))
      _ = ∑ e ∈ I, (2*k^2)*(bad e).card := Finset.mul_sum ..
      _ ≤ ∑ _e ∈ I, (P T).card := sum_le_sum perEdge
      _ = I.card * (P T).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hi
    have twoLost : 2*(P T \ P S).card ≤ (P T).card := by
      apply Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using mass) (show 0 < k^2 by positivity)

    have hsub : P S ⊆ P T := subP (erase_subset ..)
    have hdiff := card_sdiff_add_card_eq_card hsub
    change (P T).card ≤ 2*(P S).card
    omega
  have pos (S : Finset V) : 0 < (P S).card := by
    induction S using Finset.induction_on with
    | empty =>
      apply card_pos.mpr
      refine ⟨fun _ => ⟨0,by omega⟩, memP.mpr ?_⟩
      intro e he hsub
      have := three e he
      simp_all
    | @insert x S hx ih =>
      have h := growth (insert x S) x (mem_insert_self ..)
      rw [erase_insert hx] at h
      omega
  obtain ⟨c,hc⟩ := card_pos.mp (pos univ)
  exact ⟨c,fun e he => memP.mp hc e he (subset_univ _)⟩

/-- Two monochromatic triples through one point with the same positive step
must coincide in any coloring with no monochromatic four-term progression. -/
private theorem starts_eq {n a b d x : ℕ} {f : ℕ → ℕ} (hd : 0 < d)
    (noFour : ¬ ∃ s r : ℕ, 0 < r ∧ ∀ i < 4,
      s+i*r ∈ Icc 1 n ∧ f (s+i*r) = f s)
    (A : ∀ i < 3, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f x)
    (B : ∀ i < 3, b+i*d ∈ Icc 1 n ∧ f (b+i*d) = f x)
    (ax : x = a ∨ x = a+d ∨ x = a+2*d)
    (bx : x = b ∨ x = b+d ∨ x = b+2*d) : a = b := by
  have exclude (u v : ℕ)
      (U : ∀ i < 3, u+i*d ∈ Icc 1 n ∧ f (u+i*d) = f x)
      (V : ∀ i < 3, v+i*d ∈ Icc 1 n ∧ f (v+i*d) = f x)
      (ux : x = u ∨ x = u+d ∨ x = u+2*d)
      (vx : x = v ∨ x = v+d ∨ x = v+2*d) : ¬ u < v := by
    intro hlt
    apply noFour
    refine ⟨u,d,hd,fun i hi => ?_⟩
    have hu : f u = f x := by simpa using (U 0 (by decide)).2
    by_cases h : i < 3
    · exact ⟨(U i h).1,(U i h).2.trans hu.symm⟩
    have h3 : i = 3 := by omega
    have hit : u+i*d = v+d ∨ u+i*d = v+2*d := by subst i; omega
    have hlast : u+i*d ∈ Icc 1 n ∧ f (u+i*d) = f x := by
      rcases hit with h | h
      · simpa [h] using V 1 (by decide)
      · simpa [h] using V 2 (by decide)
    exact ⟨hlast.1,hlast.2.trans hu.symm⟩
  exact le_antisymm (le_of_not_gt (exclude b a B A bx ax)) (le_of_not_gt (exclude a b A B ax bx))

/-- Outside any exceptional set, at most k² common differences per point
give a three-term-progression-free cover costing 2qk at any interval length. -/
theorem cover_outside_exceptions (n q k : ℕ) (hk : 0 < k) (f : ℕ → ℕ)
    (bound : ∀ x ∈ Icc 1 n, f x < q)
    (noFour : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a)
    (U : Finset ℕ) (D : ℕ → Finset ℕ) (size : ∀ x ∈ Icc 1 n, x ∉ U → (D x).card ≤ k^2)
    (steps : ∀ a d : ℕ, 0 < d → 1 ≤ a → a+2*d ≤ n →
      f a = f (a+d) → f (a+d) = f (a+2*d) → ∀ x ∈ ({a,a+d,a+2*d} : Finset ℕ), d ∈ D x) :
    ∃ B : Fin (q*(2*k)) → Finset ℕ, Icc 1 n \ U ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let V := ↥(Icc 1 n)
  let pairs := ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun p : ℕ × ℕ =>
    (p.1+2*p.2 ≤ n ∧ f p.1 = f (p.1+p.2) ∧ f (p.1+p.2) = f (p.1+2*p.2)) ∧
    (p.1 ∉ U ∧ p.1+p.2 ∉ U ∧ p.1+2*p.2 ∉ U))
  let edge (p : ℕ × ℕ) := (univ : Finset V).filter (fun v =>
    v.val = p.1 ∨ v.val = p.1+p.2 ∨ v.val = p.1+2*p.2)
  let E := pairs.image edge
  have info {a d : ℕ} (h : (a,d) ∈ pairs) :
      1 ≤ a ∧ 0 < d ∧ a+2*d ≤ n ∧ f a = f (a+d) ∧ f (a+d) = f (a+2*d) := by
    obtain ⟨hu,hs⟩ := mem_filter.mp h
    obtain ⟨ha,hd⟩ := mem_product.mp hu
    exact ⟨(mem_Icc.mp ha).1,(mem_Icc.mp hd).1,hs.1⟩
  have atEdge (p : ℕ × ℕ) (v : V) :
      v ∈ edge p ↔ v.val = p.1 ∨ v.val = p.1+p.2 ∨ v.val = p.1+2*p.2 := by simp [edge]
  have three : ∀ e ∈ E, e.card = 3 := by
    intro e he
    obtain ⟨⟨a,d⟩,hp,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hd,hn,-,-⟩ := info hp
    let u : V := ⟨a,mem_Icc.mpr ⟨ha,by omega⟩⟩
    let v : V := ⟨a+d,mem_Icc.mpr ⟨by omega,by omega⟩⟩
    let w : V := ⟨a+2*d,mem_Icc.mpr ⟨by omega,hn⟩⟩
    apply card_eq_three.mpr
    refine ⟨u,v,w,?_,?_,?_,?_⟩
    · intro h; have : a = a+d := congrArg Subtype.val h; omega
    · intro h; have : a = a+2*d := congrArg Subtype.val h; omega
    · intro h; have : a+d = a+2*d := congrArg Subtype.val h; omega
    · ext y
      simp only [atEdge,mem_insert,mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr (Subtype.ext h))
      · rintro (rfl | rfl | rfl) <;> simp [u,v,w]
  have degree (x : V) : (E.filter (fun e => x ∈ e)).card ≤ k^2 := by
    let I := pairs.filter (fun p => x ∈ edge p)
    have hit {a d : ℕ} (h : (a,d) ∈ I) :
        x.val = a ∨ x.val = a+d ∨ x.val = a+2*d := (atEdge _ _).mp (mem_filter.mp h).2
    have outside {a d : ℕ} (h : (a,d) ∈ I) : x.val ∉ U := by
      obtain ⟨h₀,h₁,h₂⟩ := (mem_filter.mp (mem_filter.mp h).1).2.2
      rcases hit h with t | t | t
      · simpa only [t] using h₀
      · simpa only [t] using h₁
      · simpa only [t] using h₂
    have entire {a d : ℕ} (h : (a,d) ∈ I) :
        ∀ i < 3, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f x.val := by
      obtain ⟨ha,hd,hn,h₁,h₂⟩ := info (mem_filter.mp h).1
      have hx : f a = f x.val := by rcases hit h with t | t | t <;> rw [t] <;> grind
      intro i hi
      interval_cases i <;> simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,mem_Icc] <;> grind
    have bounds : I.card ≤ (D x.val).card := by
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨a,d⟩ h
        obtain ⟨ha,hd,hn,h₁,h₂⟩ := info (mem_filter.mp h).1
        exact steps a d hd ha hn h₁ h₂ _ (by simpa only [mem_insert,mem_singleton] using hit h)
      · rintro ⟨a,d⟩ h ⟨b,d'⟩ h' rfl'
        change d = d' at rfl'
        subst d'
        exact Prod.ext (starts_eq (info (mem_filter.mp h).1).2.1 noFour
          (entire h) (entire h') (hit h) (hit h')) rfl
    have sub : E.filter (fun e => x ∈ e) ⊆ I.image edge := by
      intro e he
      obtain ⟨hE,hx⟩ := mem_filter.mp he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hE
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩,rfl⟩
    apply (card_mono sub).trans (card_image_le.trans ?_)
    by_cases hI : I.Nonempty
    · obtain ⟨⟨a,d⟩,hp⟩ := hI
      exact bounds.trans (size _ x.property (outside hp))
    · simp [not_nonempty_iff_eq_empty.mp hI]
  obtain ⟨c,hc⟩ := color_triples E k hk three degree
  let L := Fin q × Fin (2*k)
  let index := Fintype.equivFinOfCardEq (α := L) (n := q*(2*k)) (by simp [L])
  let label (x : V) : L := (⟨f x.val,bound _ x.property⟩,c x)
  let B (i : Fin (q*(2*k))) := ((univ : Finset V).filter
      (fun x => x.val ∉ U ∧ index (label x) = i)).image Subtype.val
  have cell {x : ℕ} {i : Fin (q*(2*k))} (h : x ∈ B i) :
      ∃ hx : x ∈ Icc 1 n, x ∉ U ∧ label ⟨x,hx⟩ = index.symm i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨v.property,(mem_filter.mp hv).2.1,index.eq_symm_apply.mpr (mem_filter.mp hv).2.2⟩
  refine ⟨B,?_,fun i => ⟨fun x hx => (cell hx).choose,?_⟩⟩
  · intro x hx
    let v : V := ⟨x,(mem_sdiff.mp hx).1⟩
    exact mem_biUnion.mpr ⟨index (label v),mem_univ _,mem_image.mpr
      ⟨v,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2,rfl⟩,rfl⟩⟩
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a,d,hd,hm⟩
  have h0 : a ∈ B i := by simpa using hm 0 (by decide)
  have h1 : a+d ∈ B i := by simpa using hm 1 (by decide)
  have h2 : a+2*d ∈ B i := hm 2 (by decide)
  obtain ⟨hA,hAu,ha⟩ := cell h0
  obtain ⟨hB,hBu,hb⟩ := cell h1
  obtain ⟨hC,hCu,hw⟩ := cell h2
  have f1 : f a = f (a+d) := congrArg (fun (t : L) => t.1.val) (ha.trans hb.symm)
  have f2 : f (a+d) = f (a+2*d) := congrArg (fun (t : L) => t.1.val) (hb.trans hw.symm)
  have hp : (a,d) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hA,mem_Icc.mpr
    ⟨hd,by have := (mem_Icc.mp hC).2; omega⟩⟩,⟨(mem_Icc.mp hC).2,f1,f2⟩,hAu,hBu,hCu⟩
  apply hc (edge (a,d)) (mem_image.mpr ⟨_,hp,rfl⟩)
  refine ⟨(index.symm i).2,fun v hv => ?_⟩
  rcases (atEdge _ _).mp hv with h | h | h
  · have eq : v = ⟨a,hA⟩ := Subtype.ext h
    exact eq ▸ congrArg Prod.snd ha
  · have eq : v = ⟨a+d,hB⟩ := Subtype.ext h
    exact eq ▸ congrArg Prod.snd hb
  · have eq : v = ⟨a+2*d,hC⟩ := Subtype.ext h
    exact eq ▸ congrArg Prod.snd hw

private theorem combine_covers {n u v : ℕ} {U : Finset ℕ}
    (B : Fin u → Finset ℕ) (F : Fin v → Finset ℕ)
    (bc : Icc 1 n \ U ⊆ univ.biUnion B) (fc : U ⊆ univ.biUnion F)
    (bf : ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
    (ff : ∀ i, F i ⊆ Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) :
    ∃ G : Fin (u+v) → Finset ℕ, Icc 1 n ⊆ univ.biUnion G ∧
      ∀ i, G i ⊆ Icc 1 n ∧ ((G i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  classical
  let G (i : Fin (u+v)) := Sum.elim B F (finSumFinEquiv.symm i)
  refine ⟨G,fun x hx => ?_,fun i => ?_⟩
  · by_cases h : x ∈ U
    · obtain ⟨j,-,hj⟩ := mem_biUnion.mp (fc h)
      exact mem_biUnion.mpr ⟨finSumFinEquiv (Sum.inr j),mem_univ _,by simpa [G] using hj⟩
    · obtain ⟨j,-,hj⟩ := mem_biUnion.mp (bc (mem_sdiff.mpr ⟨hx,h⟩))
      exact mem_biUnion.mpr ⟨finSumFinEquiv (Sum.inl j),mem_univ _,by simpa [G] using hj⟩
  · cases h : finSumFinEquiv.symm i with
    | inl j => simpa [G,h] using bf j
    | inr j => simpa [G,h] using ff j

/-- Only the high-incidence points need a further coloring argument.
At each eligible k the remaining case requires that these points alone
cannot be covered by qk three-term-progression-free colors. -/
theorem ramsey_of_concentrated_steps
    (hard : ∃ σ D : ℝ, 1/2 < σ ∧ 0 < D ∧ ∀ n q : ℕ, 2 ≤ n →
      ∀ f : ℕ → ℕ, (∀ x ∈ Icc 1 n, f x < q) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a+i*d ∈ Icc 1 n ∧ f (a+i*d) = f a) →
      (∀ k : ℕ, 0 < k → k^3 ≤ q^2 →
        let hot := (Icc 1 n).filter (fun x => k^2 <
        ((Icc 1 n).filter (fun d => ∃ a ∈ Icc 1 n, a+2*d ≤ n ∧
          f a = f (a+d) ∧ f (a+d) = f (a+2*d) ∧ x ∈ ({a,a+d,a+2*d} : Finset ℕ))).card)
        ¬ ∃ F : Fin (q*k) → Finset ℕ, hot ⊆ univ.biUnion F ∧
          ∀ i, F i ⊆ Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
      ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 n ⊆ univ.biUnion B ∧
        (∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        (t:ℝ)^σ ≤ D*q) :
    H2 := by
  classical
  obtain ⟨σ,D,hσ,hD,hard⟩ := hard
  refine ⟨min σ (3/5),max D 3,lt_min hσ (by norm_num),lt_max_of_lt_left hD,?_⟩
  intro n q hn f bound noFour
  let diffs (x : ℕ) := (Icc 1 n).filter (fun d => ∃ a ∈ Icc 1 n, a+2*d ≤ n ∧
    f a = f (a+d) ∧ f (a+d) = f (a+2*d) ∧ x ∈ ({a,a+d,a+2*d} : Finset ℕ))
  have finish {s K : ℝ} {t : ℕ} (B : Fin t → Finset ℕ) (cov : Icc 1 n ⊆ univ.biUnion B)
      (free : ∀ i, B i ⊆ Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3)
      (hs : min σ (3/5) ≤ s) (hK : K ≤ max D 3) (price : (t:ℝ)^s ≤ K*q) :
      ∃ u : ℕ, ∃ F : Fin u → Finset ℕ, Icc 1 n ⊆ univ.biUnion F ∧
        (∀ i, F i ⊆ Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
        (u:ℝ)^(min σ (3/5)) ≤ max D 3*q := by
    obtain ⟨i,-,-⟩ := mem_biUnion.mp (cov (mem_Icc.mpr ⟨le_rfl,by omega⟩ : 1 ∈ Icc 1 n))
    have ht : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by have := i.isLt; omega)
    exact ⟨t,B,cov,free,(Real.rpow_le_rpow_of_exponent_le ht hs).trans
      (price.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg q)))⟩
  let hot (k : ℕ) := (Icc 1 n).filter (fun x => k^2 < (diffs x).card)
  let cheap (k : ℕ) := ∃ F : Fin (q*k) → Finset ℕ, hot k ⊆ univ.biUnion F ∧
    ∀ i, F i ⊆ Icc 1 n ∧ ((F i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3
  by_cases low : ∃ k : ℕ, 0 < k ∧ k^3 ≤ q^2 ∧ cheap k
  · obtain ⟨k,hk,hscale,F,hfc,hff⟩ := low
    obtain ⟨B,bc,bf⟩ := cover_outside_exceptions n q k hk f bound noFour (hot k) diffs
      (fun x hx exc => le_of_not_gt (fun h => exc (mem_filter.mpr ⟨hx,h⟩)))
      (fun a d hd ha hn' hf hg x hx => mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,by omega⟩,a,mem_Icc.mpr ⟨ha,by omega⟩,hn',hf,hg,hx⟩)
    obtain ⟨G,cov,free⟩ := combine_covers B F bc hfc bf hff
    apply finish G cov free (min_le_right ..) (le_max_right ..)
    have cube : (q*(2*k)+q*k)^3 ≤ (3*q)^5 := calc
      _ = 27*q^3*k^3 := by ring
      _ ≤ 27*q^3*q^2 := Nat.mul_le_mul_left _ hscale
      _ ≤ (3*q)^5 := by ring_nf; omega
    have rCube : ((q*(2*k)+q*k : ℕ) : ℝ)^3 ≤ (3*(q:ℝ))^5 := by exact_mod_cast cube
    have hpow : ((((q*(2*k)+q*k : ℕ) : ℝ)^(3/5:ℝ))^5) ≤ (3*(q:ℝ))^5 := by
      rw [← Real.rpow_natCast (n := 5), ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using rCube
    by_contra! h
    exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ h (by positivity) (by decide))
  · push Not at low
    obtain ⟨t,B,cov,free,price⟩ := hard n q hn f bound noFour low
    exact finish B cov free (min_le_left ..) (le_max_left ..) price

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1
